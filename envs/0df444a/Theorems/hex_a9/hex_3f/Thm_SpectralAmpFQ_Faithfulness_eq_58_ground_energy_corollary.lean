-- Prove2me | Theorems.hex_a9.hex_3f.Thm_SpectralAmpFQ_Faithfulness_eq_58_ground_energy_corollary
-- name    : SpectralAmpFQ.Faithfulness.eq_58_ground_energy_corollary
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-14T22:18:45.197104+00:00
-- url     : https://prove2.me/theorems/a93f36a8-90eb-5035-9d08-a5b583b13567
-- title:
--   Eq. (58) at the fermionic ground energy (with spin): $E_0$ attained, window $0\le E_{\mathrm{gap}}\le\lambda_{\mathrm{SOS}}$, $\lambda_{\mathrm{eff}}=O(\eta\Delta^{-1.5}+\eta^{1.5}\Delta^{-1})$
-- statement:
--   Let $N^{1/3}=2^{n_p}-1$ with $n_p\ge1$, $\eta\ge1$, $\Omega>0$, nuclear charges $\zeta_\ell\ge0$ with $Z_{\mathrm{tot}}=\sum_\ell\zeta_\ell$, a number $d$ of internal (spin) states per electron ($d=2$ for electrons), and $\eta\le dN$. Let $H=T+V+U$, $\beta=\eta\lambda_{\mathrm{out}}+\beta_{\mathrm{nuc}}$ and $\lambda_{\mathrm{SOS}}$ (first line of (38)). Let $E_0$ be the **fermionic ground-state energy**, the infimum of $\operatorname{Re}\langle\psi|H\otimes I_{\mathrm{spin}}|\psi\rangle$ over normalized $\psi$ on the momentum-and-spin labels that are antisymmetric under exchange of electrons (definition `Fermionic`), and let $E_{\mathrm{gap}}=E_0+\beta$. Then:
--
--   1. Some normalized antisymmetric $\psi$ has $\operatorname{Re}\langle\psi|H\otimes I|\psi\rangle=E_0$, and every normalized antisymmetric $\psi$ has $\operatorname{Re}\langle\psi|H\otimes I|\psi\rangle\ge E_0$. In particular $E_0$ satisfies the hypothesis `AboveGround H E₀` of the published Eq. (58).
--   2. $0\le E_{\mathrm{gap}}\le\lambda_{\mathrm{SOS}}$, i.e. $-\beta\le E_0\le\lambda_{\mathrm{SOS}}-\beta$.
--   3. $(\lambda_{\mathrm{SOS}}-E_{\mathrm{gap}})E_{\mathrm{gap}}\ge0$, so $\lambda_{\mathrm{eff}}^2=(\lambda_{\mathrm{SOS}}-E_{\mathrm{gap}})E_{\mathrm{gap}}$ exactly. If $n_p\ge2$, then also $\lambda_{\mathrm{SOS}}>0$, $2E_{\mathrm{gap}}/\lambda_{\mathrm{SOS}}-1\in[-1,1]$, and the ground eigenphase $\phi_0=\arccos(2E_{\mathrm{gap}}/\lambda_{\mathrm{SOS}}-1)$ of Eq. (2) satisfies $\cos\phi_0=2E_{\mathrm{gap}}/\lambda_{\mathrm{SOS}}-1$.
--   4. Fix $c_Z,c_\beta,c_E\ge0$ and $\Delta_0>0$. There is $C>0$, depending only on these (not on $d$, $\eta$, $n_p$, $\Omega$ or the nuclei), such that whenever in addition $Z_{\mathrm{tot}}\le c_Z\eta$, $\beta_{\mathrm{nuc}}\le c_\beta\eta\Delta^{-1}$, $\Delta\le\Delta_0$ and $E_0\le c_E\eta$,
--   $$\lambda_{\mathrm{eff}}=\sqrt{(\lambda_{\mathrm{SOS}}-E_{\mathrm{gap}})E_{\mathrm{gap}}}\le C\big(\eta\Delta^{-3/2}+\eta^{3/2}\Delta^{-1}\big).$$
--
--   This corollary is not labelled in the paper. It is Eq. (58) evaluated at the physical ground energy, requested by the faithfulness review of 2026-12-09.
--
--   Differences from the source:
--   - reading: the true ground-state electronic energy E₀ of the η electrons (pp. 3, 8, 16) → fermiGround d: the infimum of Re⟨ψ|H ⊗ I_spin|ψ⟩ over normalized ψ on the labels (Fin η → G × Fin d) that are antisymmetric under permutations of the electrons; attainment, the lower-bound property and AboveGround H E₀ are proved conclusions; reason: the paper's H acts on momentum registers only and its benchmark E₀ (p. 16, Hartree-Fock upper bounds for molecules and metals) is the energy of spin-½ electrons, i.e. of states antisymmetric in momentum and spin together; the faithfulness review asks for the witness at the physical E₀
--   - generalization: spin-½ electrons (d = 2) → any number d of internal states per electron; reason: d = 2 is the paper's case; d = 1 (the spin-polarized sector) and other d are included, and the conclusions hold for each
--   - encoding: η electrons on N = (2^{n_p} − 1)³ plane waves with spin (implicit) → hypothesis η ≤ d·(2^{n_p} − 1)³; reason: exactly the case in which a nonzero antisymmetric state exists; it only excludes cases where E₀ is undefined
--   - encoding: the eigenphase ϕ₀ = arccos(2E_gap/λ_SOS − 1) of Eq. (2), λ_eff of Eq. (3) → 0 ≤ E_gap ≤ λ_SOS, (λ_SOS − E_gap)E_gap ≥ 0 and λ_eff² = (λ_SOS − E_gap)E_gap for n_p ≥ 1; λ_SOS > 0, 2E_gap/λ_SOS − 1 ∈ [−1, 1] and cos ϕ₀ = 2E_gap/λ_SOS − 1 for n_p ≥ 2; reason: n_p = 1 is the one-point grid with G₀ = ∅ and λ_SOS = 0, where Eq. (2) divides by zero; the condition only excludes that undefined case
--   - reading: λ_eff = O(η∆^{-1.5} + η^{1.5}∆^{-1}) → ∃ C > 0 depending only on c_Z, c_β, c_E, ∆₀, uniform over d, η ≥ 1, n_p ≥ 1, Ω > 0, η ≤ dN and the nuclei, under the hypothesis ∆ ≤ ∆₀; reason: uniform reading of O(·), as in the published Eq. (58); ∆ must be bounded because E₀ = O(η) carries no ∆-dependence; the paper's regime is the continuum limit ∆^{-1} → ∞ (p. 9)
--   - reading: charge neutrality, Z_tot = O(η) (Section III assumption) → hypotheses ζ_ℓ ≥ 0 and Σ_ℓ ζ_ℓ ≤ c_Z·η; reason: the paper states the Section III scalings as assumptions; nuclear charges are nonnegative
--   - generalization: E₀ = O(η), derived from E₀ < E_HF = O(η) (51)-(53) → hypothesis E₀ ≤ c_E·η on the fermionic E₀; reason: an upper bound is all the paper uses and all E_HF provides; the derivation from E_HF is a special case
--   - generalization: β_nuc = O(η) (p. 9) → hypothesis β_nuc ≤ c_β·η·∆^{-1}, the form of Appendix A (A19); reason: implied by β_nuc ≤ c·η when ∆ ≤ ∆₀ (take c_β = c·∆₀), so the Lean hypothesis is weaker
--   - generalization: positive nuclear charges ζ_ℓ → real charges ζ_ℓ ≥ 0; reason: the window's upper end (published Eq. (37)) needs only ζ_ℓ ≥ 0; positive charges are a special case
-- source:
--   arXiv:2607.15358v1, Eq. (58) (scaling of the effective 1-norm λeff, Section III), p. 9 (with Eqs. (2), (3), p. 3; (26), p. 5; (37), p. 6; p. 16)

import Mathlib
import Definitions.hex_78.hex_84.Def_SpectralAmpFQ_Norms
import Definitions.hex_4f.hex_eb.Def_SpectralAmpFQ_Faithfulness_Fermionic

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

namespace SpectralAmpFQ.Faithfulness

open SpectralAmpFQ

/-- Ground-energy corollary of Eq. (58) (arXiv:2607.15358v1, Eq. (58), p. 9, with Eqs. (2), (3),
(26), (37), pp. 3, 5-6, and p. 16). Let `N^{1/3} = 2^{n_p} - 1`, `η ≥ 1`, `Ω > 0`, nonnegative
nuclear charges, `d` internal (spin) states per electron (`d = 2` for electrons) and `η ≤ d·N` (so
that η electrons fit antisymmetrically on the `d·N` spin-orbitals). Let `E₀ = fermiGround` be the
fermionic ground-state energy (the infimum of `Re ⟨ψ|H ⊗ I_spin|ψ⟩` over normalized `ψ` on the
momentum-and-spin labels, antisymmetric under exchange of electrons) and `E_gap = E₀ + β`. Then
(i) `E₀` is attained by a normalized antisymmetric `ψ` and is a lower bound for every such `ψ`, and
`AboveGround H E₀` holds;
(ii) `0 ≤ E_gap ≤ λ_SOS` (the physical window `-β ≤ E₀ ≤ λ_SOS - β`);
(iii) `(λ_SOS - E_gap) E_gap ≥ 0` and `λ_eff² = (λ_SOS - E_gap) E_gap`; for `n_p ≥ 2` moreover
`λ_SOS > 0`, `2E_gap/λ_SOS - 1 ∈ [-1, 1]` and `cos ϕ₀ = 2E_gap/λ_SOS - 1` for the ground eigenphase
`ϕ₀ = arccos(2E_gap/λ_SOS - 1)` of Eq. (2);
(iv) under the Section III assumptions (`Z_tot ≤ c_Z η`, `β_nuc ≤ c_β η Δ⁻¹`, `Δ ≤ Δ₀`) and
`E₀ ≤ c_E η`, `λ_eff(E₀) ≤ C (η Δ^{-3/2} + η^{3/2} Δ⁻¹)` with `C` depending only on
`c_Z, c_β, c_E, Δ₀`. -/
theorem eq_58_ground_energy_corollary :
    (∀ (d η np L : ℕ) (Ω : ℝ) (ζ : Fin L → ℝ) (R : Fin L → Fin 3 → ℝ),
      1 ≤ η → 1 ≤ np → 0 < Ω → (∀ ℓ, 0 ≤ ζ ℓ) → η ≤ d * npGrid np ^ 3 →
      let H : Matrix (Reg η (npGrid np)) (Reg η (npGrid np)) ℂ := Ham η (npGrid np) Ω ζ R
      let E₀ : ℝ := fermiGround d η (npGrid np) Ω ζ R
      let g : ℝ := E₀ + shiftBeta η (npGrid np) Ω ζ R
      let Λ : ℝ := lamSOS η np Ω (∑ ℓ, ζ ℓ)
      (∃ ψ : SpinReg η (npGrid np) d → ℂ, IsAntisym ψ ∧ dotProduct (star ψ) ψ = 1 ∧
        (dotProduct (star ψ) ((spinExt d H).mulVec ψ)).re = E₀) ∧
      (∀ ψ : SpinReg η (npGrid np) d → ℂ, IsAntisym ψ → dotProduct (star ψ) ψ = 1 →
        E₀ ≤ (dotProduct (star ψ) ((spinExt d H).mulVec ψ)).re) ∧
      AboveGround H E₀ ∧
      0 ≤ g ∧ g ≤ Λ ∧
      0 ≤ (Λ - g) * g ∧ lamEff Λ g ^ 2 = (Λ - g) * g ∧
      (2 ≤ np →
        0 < Λ ∧ -1 ≤ 2 * g / Λ - 1 ∧ 2 * g / Λ - 1 ≤ 1 ∧
        Real.cos (Real.arccos (2 * g / Λ - 1)) = 2 * g / Λ - 1)) ∧
    (∀ cZ cβ cE Δ₀ : ℝ, 0 ≤ cZ → 0 ≤ cβ → 0 ≤ cE → 0 < Δ₀ →
      ∃ C : ℝ, 0 < C ∧ ∀ (d η np L : ℕ) (Ω : ℝ) (ζ : Fin L → ℝ) (R : Fin L → Fin 3 → ℝ),
        1 ≤ η → 1 ≤ np → 0 < Ω → (∀ ℓ, 0 ≤ ζ ℓ) → ∑ ℓ, ζ ℓ ≤ cZ * η →
        betaNuc (npGrid np) Ω ζ R ≤ cβ * η * invSpacing (npGrid np) Ω →
        spacing (npGrid np) Ω ≤ Δ₀ →
        η ≤ d * npGrid np ^ 3 →
        fermiGround d η (npGrid np) Ω ζ R ≤ cE * η →
        lamEff (lamSOS η np Ω (∑ ℓ, ζ ℓ))
            (fermiGround d η (npGrid np) Ω ζ R + shiftBeta η (npGrid np) Ω ζ R) ≤
          C * ((η : ℝ) * invSpacing (npGrid np) Ω ^ ((3 : ℝ) / 2)
            + (η : ℝ) ^ ((3 : ℝ) / 2) * invSpacing (npGrid np) Ω)) := by sorry

end SpectralAmpFQ.Faithfulness
