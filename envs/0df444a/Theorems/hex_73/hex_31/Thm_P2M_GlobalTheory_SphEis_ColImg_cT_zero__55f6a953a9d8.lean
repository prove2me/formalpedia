-- Prove2me | Theorems.hex_73.hex_31.Thm_P2M_GlobalTheory_SphEis_ColImg_cT_zero__55f6a953a9d8
-- name    : P2M_GlobalTheory_SphEis_ColImg_cT_zero__55f6a953a9d8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T06:09:25.661092+00:00
-- url     : https://prove2.me/theorems/733143fc-fa7a-559a-b6dc-becf80a18f62
-- title:
--   P2 M Global Theory Sph Eis Col Img c T zero  55f6a953a9d8: P2 M Global Theory Sph Eis Col Img c T zero  55f6a953a9d8
-- statement:
--   The P2 M Global Theory Sph Eis Col Img c T zero  55f6a953a9d8 construction uses the P2 M Global Theory Sph Eis Col Img c T zero  55f6a953a9d8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryAdelicPointPrescribedFrameImages.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryAdelicPointPrescribedFrameImages.lean#L22-L23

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
variable {S : Type} [CommRing S] (s : S →+* S)

theorem P2M_GlobalTheory_SphEis_ColImg_cT_zero__55f6a953a9d8 {a b : Type} : cT s (0 : Matrix a b S) = 0 := by sorry

alias «GlobalTheory».«SphEis».«ColImg».«cT_zero'» := P2M_GlobalTheory_SphEis_ColImg_cT_zero__55f6a953a9d8
