-- Prove2me | Theorems.hex_75.hex_b5.Thm_GlobalTheory_NL_GradedLat_val_mul_ge_left
-- name    : GlobalTheory.NL.GradedLat.val_mul_ge_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:33:37.167005+00:00
-- url     : https://prove2.me/theorems/75b53f81-56cf-4bc7-8d21-ec18ef0cb3e6
-- title:
--   Graded Lat: val mul ge left
-- statement:
--   The Graded Lat construction uses the val mul ge left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachExpansionLatticeGradedOfLevelLe.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachExpansionLatticeGradedOfLevelLe.lean#L29-L30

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
variable {L : Type} [Field L] (v : AddValuation L (WithTop ℚ))

theorem GlobalTheory.NL.GradedLat.val_mul_ge_left {a b : L} {r : WithTop ℚ} (ha : r ≤ v a) (hb : 0 ≤ v b) : r ≤ v (a * b) := by sorry
