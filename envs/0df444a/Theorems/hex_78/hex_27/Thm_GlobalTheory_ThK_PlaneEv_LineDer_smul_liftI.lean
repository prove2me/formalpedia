-- Prove2me | Theorems.hex_78.hex_27.Thm_GlobalTheory_ThK_PlaneEv_LineDer_smul_liftI
-- name    : GlobalTheory.ThK.PlaneEv.LineDer.smul_liftI
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:31:43.682999+00:00
-- url     : https://prove2.me/theorems/78275e73-0824-5c28-9a2f-dbba73383256
-- title:
--   Line Der: smul lift I
-- statement:
--   The Line Der construction uses the smul lift I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxDerivativeExistence.lean#L22-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxDerivativeExistence.lean#L22-L30

import Mathlib
import Definitions.hex_b9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesInsertZero
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_d4.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxDerivativeExistence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneEv
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneEv GlobalTheory.ThK.PlaneEv.LineDer
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.ThK.PlaneEv.LineDer.smul_liftI {κ : Type} (t : AF F) (ht : evI F t = 0) (x : κ → mixedEmbedding.mixedSpace F) : t • liftI x = 0 := by sorry
