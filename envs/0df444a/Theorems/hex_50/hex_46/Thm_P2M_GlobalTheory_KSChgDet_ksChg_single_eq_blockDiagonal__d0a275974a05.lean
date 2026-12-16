-- Prove2me | Theorems.hex_50.hex_46.Thm_P2M_GlobalTheory_KSChgDet_ksChg_single_eq_blockDiagonal__d0a275974a05
-- name    : P2M_GlobalTheory_KSChgDet_ksChg_single_eq_blockDiagonal__d0a275974a05
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T17:10:14.345675+00:00
-- url     : https://prove2.me/theorems/5046fb54-963f-5214-8177-55c3b7ef0ea5
-- title:
--   P2 M Global Theory KSChg Det ks Chg single eq block Diagonal  d0a275974a05: P2 M Global Theory KSChg Det ks Chg single eq block Diagonal  d0a275974a05
-- statement:
--   The P2 M Global Theory KSChg Det ks Chg single eq block Diagonal  d0a275974a05 construction uses the P2 M Global Theory KSChg Det ks Chg single eq block Diagonal  d0a275974a05 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetFlagTangentConjugateMatrixChangeEqOne.lean#L19-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetFlagTangentConjugateMatrixChangeEqOne.lean#L19-L33

import Mathlib
import Definitions.hex_2d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetBlockChangeOfBasisViaTwoFamiliesImplicit
import Definitions.hex_09.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBaseFrame
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_00.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLieCombIffIsCombAt
import Definitions.hex_1e.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalRingPointDualNumberSndLinearDerivation
import Definitions.hex_af.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetFlagTangentConjugateMatrixChangeEqOne
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS
open GlobalTheory.FlagMod (ev frX frVec)
open GlobalTheory.FlagTan (psiSet HIx VIx TIx IsDef IsVert KSIso)
open ReciprocityTheory.ChartRestriction.G.PullbackSections (tv)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.LogPole
open scoped Classical
open GlobalTheory GlobalTheory.KSChgDet

theorem P2M_GlobalTheory_KSChgDet_ksChg_single_eq_blockDiagonal__d0a275974a05 {E : Type} [Field E] [NumberField E] [IsCMField E]
    {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} (K : Type) [Field K] (Φ : Finset (E →+* ℂ))
    (g : ∀ σ : E →+* ℂ, Matrix (Fin (Dw.mult σ)) (Fin (Dw.mult σ)) K) (k l : HIx Dw Φ) :
    FlagTan.ksChg Φ g ((Pi.single l 1 : HIx Dw Φ → K)) k =
      Matrix.blockDiagonal' (fun τ : Φ => Matrix.kroneckerMap (· * ·)
        (g (conjEmb τ.1)).transpose (g τ.1).transpose) k l := by sorry

alias «GlobalTheory».«KSChgDet».«ksChg_single_eq_blockDiagonal'» := P2M_GlobalTheory_KSChgDet_ksChg_single_eq_blockDiagonal__d0a275974a05
