-- Prove2me | Theorems.hex_9f.hex_d5.Thm_GlobalTheory_SchrSuppFin_nhdsNE_neBot
-- name    : GlobalTheory.SchrSuppFin.nhdsNE_neBot
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:46:34.932032+00:00
-- url     : https://prove2.me/theorems/9fd5a8c0-c541-5db2-8a13-62968e1168ce
-- title:
--   Schr Supp Fin: nhds NE ne Bot
-- statement:
--   The Schr Supp Fin construction uses the nhds NE ne Bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzBruhatMatrixCoefficientCompactSupportFin.lean#L52-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzBruhatMatrixCoefficientCompactSupportFin.lean#L52-L61

import Mathlib
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_34.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLagrAt
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_b4.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatMatrixCoefficientCompactSupportFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix GlobalTheory.VacAny
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.SchrSuppFin

theorem GlobalTheory.SchrSuppFin.nhdsNE_neBot {F : Type} [Field F] [NumberField F] (v : Pl F) : (nhdsWithin (0 : Fv F v) {0}ᶜ).NeBot := by sorry
