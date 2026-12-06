-- Prove2me | Theorems.hex_ae.hex_a4.Thm_P2M_PositivityTheory_Rg_BcB_G3_ClsNormP_thetaGL_val__397c90c0db6a
-- name    : P2M_PositivityTheory_Rg_BcB_G3_ClsNormP_thetaGL_val__397c90c0db6a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T21:15:28.085797+00:00
-- url     : https://prove2.me/theorems/aea4461b-57d7-5593-afdb-247a33a251c1
-- title:
--   P2 M Positivity Theory Rg Bc B G3 Cls Norm P theta GL val  397c90c0db6a: P2 M Positivity Theory Rg Bc B G3 Cls Norm P theta GL val  397c90c0db6a
-- statement:
--   The P2 M Positivity Theory Rg Bc B G3 Cls Norm P theta GL val  397c90c0db6a construction uses the P2 M Positivity Theory Rg Bc B G3 Cls Norm P theta GL val  397c90c0db6a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ThetaNormCommutation/FactorFields/PClsNorm.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ThetaNormCommutation/FactorFields/PClsNorm.lean#L11-L12

import Definitions.hex_cd.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_FactorFields_TensorCompl
import Definitions.hex_9a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormDetUnitAndTwist
import Definitions.hex_9e.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_FactorFields_PClsNorm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcB.G3
open scoped Classical TensorProduct
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G3 PositivityTheory.Rg.BcB.G3.ClsNormP

theorem P2M_PositivityTheory_Rg_BcB_G3_ClsNormP_thetaGL_val__397c90c0db6a {k : Type} [CommRing k] (n : ℕ) (c : k →+* k) (g : GL (Fin n) k) :
    (thetaGL n c g).val = GlobalTheory.Tw.Phi n k * ((g⁻¹).val.map c)ᵀ * (GlobalTheory.Tw.Phi n k)ᵀ := by sorry

alias «PositivityTheory».«Rg».«BcB».«G3».«ClsNormP».«thetaGL_val'» := P2M_PositivityTheory_Rg_BcB_G3_ClsNormP_thetaGL_val__397c90c0db6a
