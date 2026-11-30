-- Prove2me | Theorems.hex_94.hex_84.Thm_GlobalTheory_NL_GradedLat_latSpan_stable
-- name    : GlobalTheory.NL.GradedLat.latSpan_stable
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:41:43.092159+00:00
-- url     : https://prove2.me/theorems/94841348-5707-5a82-8f37-093190d52f72
-- title:
--   Graded Lat: lat Span stable
-- statement:
--   The Graded Lat construction uses the lat Span stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachExpansionLatticeGradedOfLevelLe.lean#L186-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachExpansionLatticeGradedOfLevelLe.lean#L186-L214

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_c0.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_a6.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SingleMemOfSupportSubset
import Definitions.hex_2f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionLatticeGradedOfLevelLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.GradedLat
variable {L M : Type} [Field L] [AddCommGroup M] [Module L M]

theorem GlobalTheory.NL.GradedLat.latSpan_stable {ι : Type} (u : L) (hu : u ≠ 0) (e : ι → ℤ → M)
    (hs : ∀ x, ∃ m : ℤ, ∀ k < m, e x k = 0) (he : ∀ x, ∃ y, ∀ k, e y k = u ^ k • e x k) :
    ∀ f ∈ latSpan (LL := L) e, (fun k => u ^ k • f k) ∈ latSpan (LL := L) e := by sorry
