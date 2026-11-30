-- Prove2me | Theorems.hex_90.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_SCoB_gen_indep
-- name    : ReciprocityTheory.ChartRestriction.G.AR.Up.SCoB.gen_indep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:44:24.110718+00:00
-- url     : https://prove2.me/theorems/90c0a7a0-a858-53b5-bd8e-5ae4e86d2a9e
-- title:
--   SCo B: gen indep
-- statement:
--   The SCo B construction uses the gen indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/SCoordStatementPfB.lean#L26-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/SCoordStatementPfB.lean#L26-L139

import Mathlib
import Definitions.hex_2a.hex_76.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPfB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.SCoB
open MvPolynomial
noncomputable section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
set_option maxHeartbeats 1000000

theorem ReciprocityTheory.ChartRestriction.G.AR.Up.SCoB.gen_indep {ιB R : Type} [Fintype ιB] [Fintype R] {N : ℕ} (σ : K →+* ℂ) (φ : Ω →+* ℂ)
    (hφ : φ.comp (algebraMap K Ω) = σ) {y : ιB → Ω} (hy : IsTranscendenceBasis K y)
    (j0 : Fin (N + 1)) (u : Fin (N + 1) → Ω) (hu0 : u j0 = 1) (t : R → Fin (N + 1) → ℂ)
    (ht : ∀ Q : MvPolynomial (R × Fin (N + 1)) K, Q ≠ 0 → eval₂ σ (fun p => t p.1 p.2) Q ≠ 0)
    (hrel : ∀ i, ∑ j, t i j * φ (u j) = 0) (hcard : Fintype.card ιB ≤ Fintype.card R) :
    ∀ p : MvPolynomial (R × {j // j ≠ j0}) Ω, p ≠ 0 → eval₂ φ (fun q => t q.1 q.2) p ≠ 0 := by sorry
