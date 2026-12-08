-- Prove2me | Theorems.hex_4a.hex_4a.Thm_ModiDiscord_premeasurement
-- name    : ModiDiscord.premeasurement
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:45:14.32957+00:00
-- url     : https://prove2.me/theorems/4a4a48f9-14cb-5701-948e-7f69e274896d
-- title:
--   Sec. V.B.2, Eqs. (91)-(93) — premeasurement of $B$ creates $E_R=E_D=S(\rho'_{AB})-S(\rho_{AB})$ across $AB:E$; minimised, the one-way deficit $\Delta^{\leftarrow}$
-- statement:
--   Let $\rho_{AB}$ be a finite-dimensional state, $\{|b\rangle\}$ an orthonormal basis of $B$, $E$ an apparatus with an orthonormal basis $\{|e_b\rangle\}$ ($d_E=d_B$) and $U_{BE}$ a unitary with $U_{BE}|b\rangle|0\rangle=|b\rangle|e_b\rangle$. For $\tilde\rho_{ABE}=U_{BE}(\rho_{AB}\otimes|0\rangle\langle0|)U_{BE}^\dagger$: $\mathrm{tr}_E\tilde\rho=\rho'_{AB}$, the state after measuring $B$ in $\{|b\rangle\}$; across the cut $AB:E$, $E_R(\tilde\rho)=E_D(\tilde\rho)=S(\rho'_{AB})-S(\rho_{AB})$ (Eq. (92)); and minimising over the basis (and the premeasurement) gives $\min E_{D,R}(\tilde\rho_{AB:E})=\Delta^{\leftarrow}(\rho_{AB})$ (Eq. (93)).
--
--   Differences from the source:
--   - reading: a measurement on B in the Neumark-extended basis {|b⟩} → an orthonormal basis f of B; reason: rank-one POVMs on B are projective measurements of an enlarged B; the statement covers every finite B
--   - encoding: {|e_b⟩} an orthonormal basis on E → g : OrthonormalBasis B ℂ (EuclideanSpace ℂ E) and the hypothesis card E = card B; reason: a basis of E indexed by the b's exists exactly when d_E = d_B
--   - reading: min over {|b⟩} of E_{D,R}(ρ̃_{AB:E}) → infimum (EReal) over f, g, e₀ and every U with U|b⟩|e₀⟩ = |b⟩|e_b⟩; reason: the value depends only on f by the first clause; E_D is the asymptotic two-way-LOCC distillable entanglement
-- source:
--   Modi, Brodutch, Cable, Paterek, Vedral, The classical-quantum boundary for correlations: discord and related measures, arXiv:1112.6238v3, Sec. V.B.2, Eqs. (91)-(93), p. 31

import Definitions.hex_68.hex_7b.Def_ModiDiscord_Distillation

open scoped ComplexConjugate ComplexOrder Kronecker Matrix

namespace ModiDiscord

/-- **Premeasurement creates entanglement equal to the entropy increase, Eqs. (91)-(93)** (Modi et
al., arXiv:1112.6238v3, Sec. V.B.2, p. 31). Let `ρ_AB` be a finite-dimensional state, `{|b⟩}` an
orthonormal basis of `B`, `E` an apparatus with an orthonormal basis `{|e_b⟩}` (so `d_E = d_B`), and
`U_BE` a unitary with `U_BE |b⟩|0⟩ = |b⟩|e_b⟩`. For `ρ̃_ABE = U_BE (ρ_AB ⊗ |0⟩⟨0|) U_BE†`:
`tr_E ρ̃ = ρ'_AB` (the state after measuring `B` in `{|b⟩}`), and across the cut `AB : E` the
relative entropy of entanglement and the distillable entanglement both equal
`S(ρ'_AB) − S(ρ_AB)` (92); minimising over the basis `{|b⟩}` (and the premeasurement) both give the
one-way deficit `Δ^←(ρ_AB) = min_{|b⟩} S(ρ'_AB) − S(ρ_AB)` (93). -/
theorem premeasurement {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] (hE : Fintype.card E = Fintype.card B)
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    (∀ (f : OrthonormalBasis B ℂ (EuclideanSpace ℂ B)) (g : OrthonormalBasis B ℂ (EuclideanSpace ℂ E)) (U : Matrix (B × E) (B × E) ℂ)
        (e₀ : E), U ∈ Matrix.unitaryGroup (B × E) ℂ →
        (∀ b, U *ᵥ (fun p => f b p.1 * QAlgorithms.ket e₀ p.2) = fun p => f b p.1 * g b p.2) →
        QAlgorithms.traceRight (premeasured ρ U e₀) = dephaseB f ρ ∧
        relEntEnt (premeasured ρ U e₀) =
          ((QAlgorithms.vnEntropy (dephaseB f ρ) - QAlgorithms.vnEntropy ρ : ℝ) : EReal) ∧
        distillableEnt (premeasured ρ U e₀) =
          ((QAlgorithms.vnEntropy (dephaseB f ρ) - QAlgorithms.vnEntropy ρ : ℝ) : EReal)) ∧
    (⨅ (f : OrthonormalBasis B ℂ (EuclideanSpace ℂ B)) (g : OrthonormalBasis B ℂ (EuclideanSpace ℂ E)) (U : Matrix (B × E) (B × E) ℂ)
        (e₀ : E) (_ : U ∈ Matrix.unitaryGroup (B × E) ℂ ∧
          ∀ b, U *ᵥ (fun p => f b p.1 * QAlgorithms.ket e₀ p.2) = fun p => f b p.1 * g b p.2),
        relEntEnt (premeasured ρ U e₀)) = ((oneWayDeficitB ρ : ℝ) : EReal) ∧
    (⨅ (f : OrthonormalBasis B ℂ (EuclideanSpace ℂ B)) (g : OrthonormalBasis B ℂ (EuclideanSpace ℂ E)) (U : Matrix (B × E) (B × E) ℂ)
        (e₀ : E) (_ : U ∈ Matrix.unitaryGroup (B × E) ℂ ∧
          ∀ b, U *ᵥ (fun p => f b p.1 * QAlgorithms.ket e₀ p.2) = fun p => f b p.1 * g b p.2),
        distillableEnt (premeasured ρ U e₀)) = ((oneWayDeficitB ρ : ℝ) : EReal) := by sorry

end ModiDiscord
