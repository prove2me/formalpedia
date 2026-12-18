-- Prove2me | Theorems.hex_71.hex_58.Thm_P2M_PositivityTheory_Rg_BcB_F_LocOk_lev__lv_750752f73d0d
-- name    : P2M_PositivityTheory_Rg_BcB_F_LocOk_lev__lv_750752f73d0d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:28:15.231684+00:00
-- url     : https://prove2.me/theorems/715898af-570c-5e60-8b42-a144b97eb7df
-- title:
--   P2 M Positivity Theory Rg Bc B F Loc Ok lev  lv 750752f73d0d: P2 M Positivity Theory Rg Bc B F Loc Ok lev  lv 750752f73d0d
-- statement:
--   The P2 M Positivity Theory Rg Bc B F Loc Ok lev  lv 750752f73d0d construction uses the P2 M Positivity Theory Rg Bc B F Loc Ok lev  lv 750752f73d0d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/AdelicHeckeBlocks/PLocOk.lean#L239-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/AdelicHeckeBlocks/PLocOk.lean#L239-L244

import Definitions.hex_05.hex_61.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameL
import Definitions.hex_bb.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactSupportDcos
import Definitions.hex_d3.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermLocallyConstant
import Definitions.hex_79.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsHalfBlockDetIntegralGLInvariant
import Definitions.hex_86.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockLevelsEqIntegralGLOfUnramified
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_5d.hex_0c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_BorelApproximation
import Definitions.hex_ec.hex_89.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ZeroContDiffOnSupported
import Definitions.hex_eb.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PLocOk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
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
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcN.F2 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.Bc.ArchbcB.B
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.LocOk
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} (d : LocData E n) {a : ℕ}

theorem P2M_PositivityTheory_Rg_BcB_F_LocOk_lev__lv_750752f73d0d (hd : d.Ok) (ha : a ≤ n) (w : Pl E) : IsLv (d.lev₂ a w) := by sorry

alias «PositivityTheory».«Rg».«BcB».«F».«LocOk».«lev₂_lv» := P2M_PositivityTheory_Rg_BcB_F_LocOk_lev__lv_750752f73d0d
