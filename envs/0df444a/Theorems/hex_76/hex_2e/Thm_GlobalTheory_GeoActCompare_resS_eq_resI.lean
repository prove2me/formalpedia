-- Prove2me | Theorems.hex_76.hex_2e.Thm_GlobalTheory_GeoActCompare_resS_eq_resI
-- name    : GlobalTheory.GeoActCompare.resS_eq_resI
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:16:31.392146+00:00
-- url     : https://prove2.me/theorems/762e0fde-acd8-55f2-b1eb-768f1d77dd83
-- title:
--   Geo Act Compare: res S eq res I
-- statement:
--   The Geo Act Compare construction uses the res S eq res I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorResIEqResS.lean#L48-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorResIEqResS.lean#L48-L48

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

theorem GlobalTheory.GeoActCompare.resS_eq_resI (w : Pl E) : resS F w = resI F w.asIdeal w.ne_bot := by sorry
