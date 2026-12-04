-- Prove2me | Theorems.hex_94.hex_b3.Thm_GlobalTheory_LoopC_PairMean_X_le_L0sub
-- name    : GlobalTheory.LoopC.PairMean.X_le_L0sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:48:18.177379+00:00
-- url     : https://prove2.me/theorems/94b3c226-355c-5e5a-a789-cd4c03bd93bd
-- title:
--   Pair Mean: X le L0sub
-- statement:
--   The Pair Mean construction uses the X le L0sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OneLeSizeZ.lean#L67-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OneLeSizeZ.lean#L67-L75

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_5b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianGenusMassEqOrbitStabilizerMass
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_17.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LoopCountExponentBound
import Definitions.hex_7d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardBiUnionLe
import Definitions.hex_3f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLatticeStatement
import Definitions.hex_44.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountTermsGramClassOverSublatticeStatement
import Definitions.hex_54.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesMeanEqGenusMeanStatement
import Definitions.hex_49.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthTransversalFlagsInfIsotropicEqBotStatement
import Definitions.hex_f4.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LiftedFlagLatticeChainSpansStatement
import Definitions.hex_ff.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PairLatticeLeLiftedPairLatticeSupIsotropicStatement
import Definitions.hex_03.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCommonSublatticeSmallDetStatement
import Definitions.hex_ae.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardSublatticesBoundedDetLeSumStatement
import Definitions.hex_dd.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_XLamLeSmulSupXLamAdmissibleFlagStatement
import Definitions.hex_a3.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceFormPosOnOrthLiftedFlagStatement
import Definitions.hex_c6.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PairIsometryUniqueOnOrthModIsotropicStatement
import Definitions.hex_32.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsPairMoveByIntegralUnipotentStatement
import Definitions.hex_3c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeSeenInDefiniteSpaceDetRankIndexStatement
import Definitions.hex_ba.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CntPrimLatticeImageIsometryStatement
import Definitions.hex_26.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneLeSizeZ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.PairMean

theorem GlobalTheory.LoopC.PairMean.X_le_L0sub {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
    (Λ : Submodule (𝓞 E) S.V) (F : LFlag S r T) : toO S (Xsp F) ≤ L0sub Λ F := by sorry
