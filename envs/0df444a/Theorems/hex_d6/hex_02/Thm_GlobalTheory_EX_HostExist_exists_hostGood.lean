-- Prove2me | Theorems.hex_d6.hex_02.Thm_GlobalTheory_EX_HostExist_exists_hostGood
-- name    : GlobalTheory.EX.HostExist.exists_hostGood
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:52:26.623967+00:00
-- url     : https://prove2.me/theorems/d6022405-2891-5ee7-b90f-ae62292296a6
-- title:
--   Host Exist: exists host Good
-- statement:
--   The Host Exist construction uses the exists host Good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HostExistenceOfChoices.lean#L179-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HostExistenceOfChoices.lean#L179-L306

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_20.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LogCondLeThree
import Definitions.hex_ad.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ScalePolynomialQuantitiesComparison
import Definitions.hex_71.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitRanksBasicBoundsLargeScale
import Definitions.hex_31.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsThinPrimeSetStatement
import Definitions.hex_d2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsTwoLargeNormOnePrimesStatement
import Definitions.hex_73.hex_14.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPrimesInProgressionBoundedStatement
import Definitions.hex_a8.hex_04.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormOnePrimeElementsStatement
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_6b.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KroneckerTwoNegEqJacobiSymTwo
import Definitions.hex_dc.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRanksRankValFrame
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_67.hex_22.Def_Development_AutomorphicArithmetic_EvenBoxes_BoxBoundForHost
import Definitions.hex_3d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HostExistenceOfChoices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX NumberField
open GlobalTheory GlobalTheory.EX GlobalTheory.EX.HostExist

theorem GlobalTheory.EX.HostExist.exists_hostGood (hThin : ThinChoice) (hNP : NormPrimes) (hSP : SmallPrimeOne) (hTops : TopsChoice) (eps C5 : ℝ)
    (he : 0 < eps) (he' : eps < 1 / 52) (hC5 : 0 < C5) :
    ∃ CT2 C8 c6 Cb x0 : ℝ, 1 ≤ C8 ∧ 0 < c6 ∧ 0 < Cb ∧ ∀ (s : Scale) (R : Ranks) (q d : ℕ), s.eps = eps → x0 ≤ s.x → s.J ≤ 4 →
      RankVal s R → 2 ≤ R.e → R.toFrame = Formalism.HC.cyclicFrame R.e → Rowq s.x s.eps R.n q d → QDq s.x s.eps C5 q d →
      Boxq s.x s.eps q d →
      ∃ (H : Host R) (q0 : ℕ), H.q = q ∧ H.d = d ∧ H.QS = 4 * R.n ∧ H.CT2 = CT2 ∧ HostGood s C8 C5 c6 Cb H q0 ∧
        R.toFrame.Shares H.TT (s.x ^ (-1 + s.eps)) := by sorry
