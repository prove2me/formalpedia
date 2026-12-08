-- Prove2me | Theorems.hex_a7.hex_30.Thm_P2M_GlobalTheory_SphEis_ColImg_adMat_one__ce6fdfe99c15
-- name    : P2M_GlobalTheory_SphEis_ColImg_adMat_one__ce6fdfe99c15
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T05:47:53.10615+00:00
-- url     : https://prove2.me/theorems/a730178b-f77b-5f93-a5d7-8234731e3ee0
-- title:
--   P2 M Global Theory Sph Eis Col Img ad Mat one  ce6fdfe99c15: P2 M Global Theory Sph Eis Col Img ad Mat one  ce6fdfe99c15
-- statement:
--   The P2 M Global Theory Sph Eis Col Img ad Mat one  ce6fdfe99c15 construction uses the P2 M Global Theory Sph Eis Col Img ad Mat one  ce6fdfe99c15 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryAdelicPointPrescribedFrameImages.lean#L130-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryAdelicPointPrescribedFrameImages.lean#L130-L130

import Mathlib
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_b5.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryAdelicPointPrescribedFrameImages
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_72.hex_d6.Thm_GlobalTheory_Mem_AnisoQuotient_cT_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine GlobalTheory.SphEis
open GlobalTheory.ResLine (IsHt SemiLat)
open GlobalTheory.Doubling (absE npow)
open Formalism.UG (cT bc)
noncomputable section
open GlobalTheory GlobalTheory.SphEis GlobalTheory.SphEis.ColImg
open Formalism.UG (cT_mul cT_one)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_SphEis_ColImg_adMat_one__ce6fdfe99c15 {a : Type} [DecidableEq a] : adMat F (1 : Matrix a a E) = 1 := by sorry

alias «GlobalTheory».«SphEis».«ColImg».«adMat_one'» := P2M_GlobalTheory_SphEis_ColImg_adMat_one__ce6fdfe99c15
