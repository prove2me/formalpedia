-- Prove2me | Theorems.hex_7f.hex_a8.Thm_P2M_PositivityTheory_PfSWUS_SwsHwfin_blk4_mul___a4242d04e6e1
-- name    : P2M_PositivityTheory_PfSWUS_SwsHwfin_blk4_mul___a4242d04e6e1
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T17:53:06.144524+00:00
-- url     : https://prove2.me/theorems/7fa8e0cf-b7a2-587f-a737-90f9c5c7111d
-- title:
--   P2 M Positivity Theory Pf SWUS Sws Hwfin blk4 mul   a4242d04e6e1: P2 M Positivity Theory Pf SWUS Sws Hwfin blk4 mul   a4242d04e6e1
-- statement:
--   The P2 M Positivity Theory Pf SWUS Sws Hwfin blk4 mul   a4242d04e6e1 construction uses the P2 M Positivity Theory Pf SWUS Sws Hwfin blk4 mul   a4242d04e6e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitarySchrodingerModel/UnitarySchrodingerLemmas/BlockMulVec/BotVBlk4MulVec.lean#L47-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitarySchrodingerModel/UnitarySchrodingerLemmas/BlockMulVec/BotVBlk4MulVec.lean#L47-L51

import Definitions.hex_19.hex_c1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_FockLatticeHeights_HWDefs
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_40.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddEquivAddHaarCharMulVecArtinianReduced
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_41.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrablePowerNormCompact
import Definitions.hex_bc.hex_70.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_BlockMulVec_BotVBlk4MulVec
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.PfSWUS PositivityTheory.PfSWUS.SwsHwfin
open GlobalTheory.StdUnn NumberField IsDedekindDomain
variable {R : Type} {n : ℕ}

theorem P2M_PositivityTheory_PfSWUS_SwsHwfin_blk4_mul___a4242d04e6e1 [CommRing R] (a b c d a' b' c' d' : Matrix (Fin n) (Fin n) R) :
    blk4 a b c d * blk4 a' b' c' d' =
      blk4 (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by sorry

alias «PositivityTheory».«PfSWUS».«SwsHwfin».«blk4_mul''» := P2M_PositivityTheory_PfSWUS_SwsHwfin_blk4_mul___a4242d04e6e1
