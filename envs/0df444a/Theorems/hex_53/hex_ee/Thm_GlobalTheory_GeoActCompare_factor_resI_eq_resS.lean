-- Prove2me | Theorems.hex_53.hex_ee.Thm_GlobalTheory_GeoActCompare_factor_resI_eq_resS
-- name    : GlobalTheory.GeoActCompare.factor_resI_eq_resS
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:37:40.245363+00:00
-- url     : https://prove2.me/theorems/53ee5151-9bad-5289-969a-0d80bcc66b6f
-- title:
--   Geo Act Compare: factor res I eq res S
-- statement:
--   The Geo Act Compare construction uses the factor res I eq res S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorResIEqResS.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorResIEqResS.lean#L56-L58

import Mathlib
import Definitions.hex_56.hex_81.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TameInvariantLevelAction
import Definitions.hex_94.hex_07.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelLiftConditions
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GeoActCompare
open NumberField IsDedekindDomain Formalism.L2.DIV
open scoped TensorProduct
variable (F : Type) {E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {F}

theorem GlobalTheory.GeoActCompare.factor_resI_eq_resS {I : Ideal (𝓞 E)} (hI : I ≠ ⊥) (w : Pl E) (h : I ≤ w.asIdeal)
    (s : Formalism.L2.Herm.intAf F E) : Ideal.Quotient.factor h (resI F I hI s) = resS F w s := by sorry
