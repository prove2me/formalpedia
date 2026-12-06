-- Prove2me | Theorems.hex_8d.hex_65.Thm_GlobalTheory_NormExact_isScale_one
-- name    : GlobalTheory.NormExact.isScale_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T00:41:36.550076+00:00
-- url     : https://prove2.me/theorems/8d6556a4-c4cc-5c3f-9865-dcd317ee2883
-- title:
--   Norm Exact: is Scale one
-- statement:
--   The Norm Exact construction uses the is Scale one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCongLevelIntG.lean#L95-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCongLevelIntG.lean#L95-L95

import Mathlib
import Definitions.hex_55.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacTheta
import Definitions.hex_8f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinPt
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_08.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmAtSmulRight
import Definitions.hex_bb.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCongLevelIntG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory
open scoped Classical
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
open Formalism.MainNotions.TaylorLogMetric (VC embT tor0 Hf lamOf area)
open GlobalTheory.NormSum (Pair Tup minorPol ratG intG)
open GlobalTheory.NormDict
open GlobalTheory GlobalTheory.NormExact
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {cc : Ideal (𝓞 D.host.K)} {δ t0 : ℂ} {Q : ℕ}

theorem GlobalTheory.NormExact.isScale_one (D : D7) : IsScale D D.host.ccK 1 := by sorry
