-- Prove2me | Theorems.hex_c3.hex_19.Thm_GlobalTheory_FlagRankTwo_core
-- name    : GlobalTheory.FlagRankTwo.core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:07:13.537511+00:00
-- url     : https://prove2.me/theorems/c3198256-5e8e-5336-9336-61e26172a97c
-- title:
--   Flag Rank Two: core
-- statement:
--   The Flag Rank Two construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPairChernExchangeIdentity.lean#L95-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPairChernExchangeIdentity.lean#L95-L138

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_68.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BracketIndepOfCofactors
import Definitions.hex_16.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairChernExchangeIdentity
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_12.hex_8f.Thm_GlobalTheory_FamSiegel_core
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_JetSer_IntTrans_core
import Theorems.hex_9e.hex_4f.Thm_GlobalTheory_SS_Dil_core
import Theorems.hex_23.hex_00.Thm_GlobalTheory_SS_FrobTorsion_core
import Theorems.hex_9b.hex_76.Thm_GlobalTheory_SS_LinCore_core
import Theorems.hex_67.hex_1c.Thm_GlobalTheory_SectionRingIso_core
import Theorems.hex_06.hex_ea.Thm_GlobalTheory_TorsFrameInt_core
import Theorems.hex_35.hex_be.Thm_GlobalTheory_UT_MixedConv_core
import Theorems.hex_d4.hex_4f.Thm_GlobalTheory_UU_SpecialPairing_core
import Theorems.hex_b5.hex_d0.Thm_GlobalTheory_UU_SymSec_core
import Theorems.hex_e8.hex_3a.Thm_GlobalTheory_UnRep_WeakApprox_core
import Theorems.hex_4d.hex_0b.Thm_GlobalTheory_ZH_MulExtend_core
import Theorems.hex_c7.hex_1d.Thm_GlobalTheory_ZM_SymmCommutant_core
import Theorems.hex_9f.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_core
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset Formalism.BasicNotions Formalism.BasicNotions.DV
open GlobalTheory GlobalTheory.FlagRankTwo

theorem GlobalTheory.FlagRankTwo.core (Z : ITh)
    (hc : ∀ (E E' : Z.VDiv) (a : Z.Ch), Z.capDeg E (Z.cD E' * a) = Z.capDeg E' (Z.cD E * a))
    (k : ℕ) (Q l m z : Z.Ch) (a b V : Z.VDiv)
    (h4 : ∀ (D : Z.VDiv) (y : Z.Ch), Z.capDeg D ((z - Z.cD V) * ((l - Z.cD a) - (m - Z.cD b)) * y) = 0)
    (h5 : ∀ y : Z.Ch, Z.capDeg V ((l - m) * y) + Z.capDeg (a - b) ((z - Z.cD V) * y) = 0) :
    Z.capDeg a (gs k l (l - Z.cD a) * Q) + Z.capDeg (b + V) (gs k (m + z) ((m - Z.cD b) + (z - Z.cD V)) * Q) =
      Z.capDeg b (gs k m (m - Z.cD b) * Q) + Z.capDeg (a + V) (gs k (l + z) ((l - Z.cD a) + (z - Z.cD V)) * Q) := by sorry
