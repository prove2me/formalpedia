-- Prove2me | Theorems.hex_b0.hex_43.Thm_ModiDiscord_monogamy_nogo
-- name    : ModiDiscord.monogamy_nogo
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:43:00.630724+00:00
-- url     : https://prove2.me/theorems/b0437378-1522-5167-9667-9a28107bfc78
-- title:
--   Sec. III.D.6 — a nonnegative, local-unitary invariant, ancilla-nonincreasing and monogamous correlation measure vanishes on separable states
-- statement:
--   Let $Q$ assign a real number to every bipartite state of finite-dimensional systems, with (a) $Q\ge0$; (b) $Q((U_X\otimes U_Y)\rho(U_X\otimes U_Y)^\dagger)=Q(\rho)$; (c) $Q(\rho_{X:ZY})\le Q(\rho_{X:Y})$ when an ancilla $Z$ in a pure state $|z_0\rangle$ is introduced on the second party; and monogamy $Q(\rho_{X:YZ})\ge Q(\rho_{X:Y})+Q(\rho_{X:Z})$ for every tripartite state. Then $Q(\rho_{AB})=0$ for every separable $\rho_{AB}$.
--
--   Differences from the source:
--   - reading: (c) 'nonincreasing when an ancilla is introduced' → Q X (Z × Y) (|z₀⟩⟨z₀|_Z ⊗ ρ_XY) ≤ Q X Y ρ_XY for every finite Z and basis state z₀, the ancilla joined to the second party in front; reason: the form the page uses (Q(σ_{A:C}) ≥ Q(σ_{A:BC}) with σ_{A:BC} = σ_AC ⊗ |0⟩_B); with (b) any pure ancilla state is a basis state
--   - encoding: a correlation measure Q on all bipartite states → Q : ∀ (X Y : Type) [Fintype, DecidableEq], Matrix (X × Y) (X × Y) ℂ → ℝ; (a), (b), (c), monogamy assumed on density matrices; reason: a family over all finite systems; the hypotheses concern states only
-- source:
--   Modi, Brodutch, Cable, Paterek, Vedral, The classical-quantum boundary for correlations: discord and related measures, arXiv:1112.6238v3, Sec. III.D.6 (monogamy no-go of Streltsov et al.), p. 21

import Definitions.hex_b3.hex_93.Def_ModiDiscord_Tripartite
import Definitions.hex_3e.hex_57.Def_MadhokDiscord_StateClasses

open scoped ComplexConjugate ComplexOrder Kronecker Matrix

namespace ModiDiscord

/-- **Monogamy forces vanishing on separable states** (Streltsov et al., as sketched in Modi et al.,
arXiv:1112.6238v3, Sec. III.D.6, p. 21). Let `Q` assign a real number to every bipartite state of
finite-dimensional systems, and suppose (a) `Q ≥ 0`; (b) `Q` is invariant under local unitaries;
(c) `Q` does not increase when an ancilla in a pure state is introduced on the second party,
`Q(ρ_{X:ZY}) ≤ Q(ρ_{X:Y})` for `ρ_{X:ZY} = ρ_XY ⊗ |z₀⟩⟨z₀|_Z`; and monogamy,
`Q(ρ_{X:YZ}) ≥ Q(ρ_{X:Y}) + Q(ρ_{X:Z})` for every tripartite state. Then `Q(ρ_AB) = 0` for every
separable state `ρ_AB`. -/
theorem monogamy_nogo
    (Q : ∀ (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y],
      Matrix (X × Y) (X × Y) ℂ → ℝ)
    (hpos : ∀ (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      (ρ : Matrix (X × Y) (X × Y) ℂ), QAlgorithms.IsDensityMatrix ρ → 0 ≤ Q X Y ρ)
    (hLU : ∀ (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      (ρ : Matrix (X × Y) (X × Y) ℂ) (U : Matrix X X ℂ) (V : Matrix Y Y ℂ), QAlgorithms.IsDensityMatrix ρ →
      U ∈ Matrix.unitaryGroup X ℂ → V ∈ Matrix.unitaryGroup Y ℂ →
      Q X Y ((U ⊗ₖ V) * ρ * (U ⊗ₖ V)ᴴ) = Q X Y ρ)
    (hanc : ∀ (X Y Z : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      [Fintype Z] [DecidableEq Z] (ρ : Matrix (X × Y) (X × Y) ℂ) (z₀ : Z), QAlgorithms.IsDensityMatrix ρ →
      Q X (Z × Y) (prependAncilla ρ z₀) ≤ Q X Y ρ)
    (hmono : ∀ (X Y Z : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      [Fintype Z] [DecidableEq Z] (ρ : Matrix (X × (Y × Z)) (X × (Y × Z)) ℂ), QAlgorithms.IsDensityMatrix ρ →
      Q X Y (traceThird ρ) + Q X Z (traceMiddle ρ) ≤ Q X (Y × Z) ρ)
    {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (ρ : Matrix (A × B) (A × B) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ)
    (hsep : MadhokDiscord.IsSeparable ρ) :
    Q A B ρ = 0 := by sorry

end ModiDiscord
