-- Prove2me | Theorems.hex_b5.hex_f7.Thm_GlobalTheory_NL_GradedLat_val_nat_nonneg
-- name    : GlobalTheory.NL.GradedLat.val_nat_nonneg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:31:03.934799+00:00
-- url     : https://prove2.me/theorems/b5f7406a-84a0-5098-be16-b65680706b1d
-- title:
--   Graded Lat: val nat nonneg
-- statement:
--   The Graded Lat construction uses the val nat nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachExpansionLatticeGradedOfLevelLe.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachExpansionLatticeGradedOfLevelLe.lean#L14-L19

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

theorem GlobalTheory.NL.GradedLat.val_nat_nonneg (n : ℕ) : 0 ≤ v (n : L) := by sorry
