-- Prove2me | Theorems.hex_62.hex_93.Thm_GlobalTheory_StdRead_cosV_smul
-- name    : GlobalTheory.StdRead.cosV_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:32:16.408591+00:00
-- url     : https://prove2.me/theorems/629357df-5fc8-580f-be21-75e4f24778d6
-- title:
--   Std Read: cos V smul
-- statement:
--   The Std Read construction uses the cos V smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsApprox.lean#L56-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsApprox.lean#L56-L68

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_8f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinPt
import Definitions.hex_1e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPeriodSq
import Definitions.hex_a9.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicPointUnitaryGroupGramOne
import Definitions.hex_24.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealMatrixApproxCongruentOneTranslate
import Definitions.hex_9d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApprox
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical Pointwise
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open Formalism.MainNotions.TaylorLogMetric (VC embT tor0 lamOf Th La Iop Qbar lamC)
open Formalism.MainNotions.StandardLatticesGL3 (TT stdL pt oddE0 Wd La0 Crv inc OhE IntU)
open GlobalTheory.NormSum (Pair intG)
open GlobalTheory.FunObj.SqNum (hatId CongOne skewLat unitBlock cosetVec)
open GlobalTheory.NormExact (Reads Setup IsFinIdl HasFinPart finPt)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (InId IsUnitDet unitChar stdFst)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.StdRead
variable {D : D7}

theorem GlobalTheory.StdRead.cosV_smul (δ : ℂ) (𝔪 : Ideal (𝓞 D.host.E)) {a d : ℕ} (z : Matrix (Fin d) (Fin a) D.host.E) (c : ℂ)
    (G : VC D a d → ℂ) : cosV δ 𝔪 z (c • G) = c • cosV δ 𝔪 z G := by sorry
