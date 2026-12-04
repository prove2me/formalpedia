-- Prove2me | Theorems.hex_a6.hex_62.Thm_UpperTheory_T3_hostOfFieldOf
-- name    : UpperTheory.T3.hostOfFieldOf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:17:49.300054+00:00
-- url     : https://prove2.me/theorems/a662ee19-0476-5458-83a5-8ad8721ff6fc
-- title:
--   T3: host Of Field Of
-- statement:
--   The T3 construction uses the host Of Field Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ShortNorms/hostOfFieldOf.lean#L159-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ShortNorms/hostOfFieldOf.lean#L159-L255

import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_d1.hex_2a.Def_Development_AutomorphicArithmetic_CharacterBoxes_Imports
import Definitions.hex_28.hex_94.Def_Development_AutomorphicArithmetic_CharacterBoxes_PairRows
import Definitions.hex_01.hex_eb.Def_Development_AutomorphicArithmetic_CharacterBoxes_RealBox
import Definitions.hex_37.hex_a9.Def_Development_AutomorphicArithmetic_MeanSquareBounds_GaussSumFunctionEq
import Definitions.hex_14.hex_5a.Def_Development_AutomorphicArithmetic_ThickFrames_topsChoiceH
import Definitions.hex_c4.hex_a3.Def_Development_AutomorphicArithmetic_ThickFrames_ThickFrame2Large
import Definitions.hex_93.hex_02.Def_Development_AutomorphicArithmetic_ShortNorms_MulLogLeRpowEventually
import Definitions.hex_cd.hex_26.Def_Development_AutomorphicArithmetic_ShortNorms_levelData
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_6b.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KroneckerTwoNegEqJacobiSymTwo
import Definitions.hex_f3.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormOneModEqOneAndOfDvd
import Definitions.hex_b4.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormOneIffOfSqrt
import Definitions.hex_c4.hex_2b.Def_Development_AutomorphicArithmetic_ShortNorms_hostOfFieldOf
import Theorems.hex_ac.hex_81.Thm_UpperTheory_BernoulliSumsFrobeniusOrbits_topsChoiceH
import Theorems.hex_b5.hex_56.Thm_UpperTheory_T3_levelData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.HC GlobalTheory.EX UpperTheory.Top HostParam.Seam

theorem UpperTheory.T3.hostOfFieldOf :
    UpperTheory.T3.ShortNorm → UpperTheory.T3.SmallOne → ∀ eps C0 : ℝ, 0 < eps → eps < 1 / 52 → 1 ≤ C0 → ∃ CT2 C8 c6 Cb x0 : ℝ, C0 ≤ C8 ∧ 0 < c6 ∧ 0 < Cb ∧
      ∀ (s : Scale) (R : Ranks) (H0 : HostAx R.toFrame) (M : ℕ) (Y : ℝ), s.eps = eps → x0 ≤ s.x → RankVal s R →
        s.J ≤ C0 → (R.o : ℝ) ≤ C0 → (H0.QS : ℝ) ≤ C0 * R.n → 0 < M → (M : ℝ) ≤ C0 → H0.QS ∣ Nat.lcm (2 ^ (R.e + 2)) M →
        PairWin s Y → PairGood M eps Y s.x H0.q H0.d → FieldRows H0.toHostRaw ⌊Y ^ (eps / 5)⌋₊ → admitted R H0 →
        ∃ (H : Host R) (q0 : ℕ), H.toHostAx = H0 ∧ H.CT2 = CT2 ∧ HostGood s C8 4 c6 Cb H q0 ∧
          R.toFrame.Shares H.TT (s.x ^ (-1 + s.eps)) := by sorry
