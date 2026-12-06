-- Prove2me | Theorems.hex_67.hex_1e.Thm_GlobalTheory_VacBridge_at_sub
-- name    : GlobalTheory.VacBridge.at_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:59:28.412969+00:00
-- url     : https://prove2.me/theorems/671e9811-e8af-55ad-9c0f-a5c89197aa18
-- title:
--   Vac Bridge: at sub
-- statement:
--   The Vac Bridge construction uses the at sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockVacuumEquationsInArchimedeanDarbouxCoordinat.lean#L162-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockVacuumEquationsInArchimedeanDarbouxCoordinat.lean#L162-L163

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_6f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPairApply
import Definitions.hex_9a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAtEvIPiInfEq
import Definitions.hex_e1.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAtOfPiInf
import Definitions.hex_68.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacuumEquationsInArchimedeanDarbouxCoordinat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.VacLn
open GlobalTheory GlobalTheory.VacBridge
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {α β : Type}

theorem GlobalTheory.VacBridge.at_sub {u u' : Matrix α β (AE F E)} (h : At (evI F) u) (h' : At (evI F) u') : At (evI F) (u - u') := by sorry
