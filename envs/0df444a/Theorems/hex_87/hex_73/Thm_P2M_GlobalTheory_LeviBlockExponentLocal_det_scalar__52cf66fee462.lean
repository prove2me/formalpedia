-- Prove2me | Theorems.hex_87.hex_73.Thm_P2M_GlobalTheory_LeviBlockExponentLocal_det_scalar__52cf66fee462
-- name    : P2M_GlobalTheory_LeviBlockExponentLocal_det_scalar__52cf66fee462
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:03:15.205555+00:00
-- url     : https://prove2.me/theorems/87730bb0-a6fd-5c36-b564-af2518876429
-- title:
--   P2 M Global Theory Levi Block Exponent Local det scalar  52cf66fee462: P2 M Global Theory Levi Block Exponent Local det scalar  52cf66fee462
-- statement:
--   The P2 M Global Theory Levi Block Exponent Local det scalar  52cf66fee462 construction uses the P2 M Global Theory Levi Block Exponent Local det scalar  52cf66fee462 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SizeMatrixCharacterLeviBlockExists.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SizeMatrixCharacterLeviBlockExists.lean#L24-L27

import Definitions.hex_16.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorOfCharCentral
import Definitions.hex_37.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SizeMatrixCharacterLeviBlockExists
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.LeviBlockExponentLocal GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
noncomputable section
open GlobalTheory GlobalTheory.LeviBlockExponentLocal
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_LeviBlockExponentLocal_det_scalar__52cf66fee462 {n : Type} [Fintype n] [DecidableEq n] (s : kˣ) :
    Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.scalar n s) = s ^ Fintype.card n := by sorry

alias «GlobalTheory».«LeviBlockExponentLocal».«det_scalar'» := P2M_GlobalTheory_LeviBlockExponentLocal_det_scalar__52cf66fee462
