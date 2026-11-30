-- Prove2me | Theorems.hex_50.hex_26.Thm_GlobalTheory_CompanionTheory_Ar_Giv_LeadForm_poly
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.LeadForm.poly
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:20:58.247136+00:00
-- url     : https://prove2.me/theorems/5026d6f5-4858-52ee-a5a6-97421fca35da
-- title:
--   Lead Form: poly
-- statement:
--   The Lead Form construction uses the poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualStackedExceptionalLeadingForm.lean#L151-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualStackedExceptionalLeadingForm.lean#L151-L270

import Mathlib
import Definitions.hex_73.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLead
import Definitions.hex_69.hex_f1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DenominatorOfSpan
import Definitions.hex_29.hex_d0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraLast
import Definitions.hex_0e.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedExceptionalLeadingForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.LeadForm
noncomputable section

theorem GlobalTheory.CompanionTheory.Ar.Giv.LeadForm.poly : ∀ (K : Type) [Field K] [NumberField K] (i : ℕ) (F F' : HermLattice K i) (T : Type) [Fintype T]
    [DecidableEq T] (b : Module.Basis T ℤ (dualLattice F)) (b' : Module.Basis T ℤ (dualLattice F'))
    (k : Type) [Field k] (α : T → k) (M : T → Fin i → k) (ρ : 𝓞 K →+* k)
    (ι : Type) [Fintype ι] [DecidableEq ι] (e : ι → Fin i → K) (j₀ : ι) (π S : 𝓞 K)
    (C D : T → ι → 𝓞 K) (lam : k) (N : ι → Fin i → k),
    LinearIndependent K e → π ≠ 0 → ρ π = 0 → ρ S ≠ 0 →
    (∀ t, algebraMap (𝓞 K) K S • (b' t : Fin i → K) = ∑ j, algebraMap (𝓞 K) K (C t j) • e j) →
    (∀ t, algebraMap (𝓞 K) K S • (b t : Fin i → K) =
      ∑ j, algebraMap (𝓞 K) K (D t j) • (if j = j₀ then algebraMap (𝓞 K) K π • e j else e j)) →
    (∀ t, ρ S * α t = ρ (C t j₀) * lam) →
    (∀ t, ρ S • M t = ∑ j, ρ (D t j) • N j) →
    ∀ (d n : ℕ) (f : MRing (stackedBlocks T)), IsMultiHomog f (bidegree d n) →
      stackedFormEval b b' f = 0 → linPointMap α M f = 0 := by sorry
