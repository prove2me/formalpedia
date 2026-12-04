-- Prove2me | Theorems.hex_5c.hex_20.Thm_UpperTheory_Top_hostOfField
-- name    : UpperTheory.Top.hostOfField
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:00:21.149478+00:00
-- url     : https://prove2.me/theorems/5c20a8c5-5556-5cc1-95a1-f97baa4899bf
-- title:
--   Top: host Of Field
-- statement:
--   The Top construction uses the host Of Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CharacterBoxes/HostOfField.lean#L8-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CharacterBoxes/HostOfField.lean#L8-L15

import Definitions.hex_25.hex_54.Def_Development_AutomorphicArithmetic_ShortNorms_Primes
import Definitions.hex_c4.hex_2b.Def_Development_AutomorphicArithmetic_ShortNorms_hostOfFieldOf
import Definitions.hex_11.hex_d1.Def_Development_AutomorphicArithmetic_ShortNorms_supplyOfAdmOf
import Definitions.hex_7e.hex_e8.Def_Development_AutomorphicArithmetic_ShortNorms_hostExOneOf
import Definitions.hex_e8.hex_50.Def_Development_AutomorphicArithmetic_CharacterBoxes_HostOfField
import Theorems.hex_31.hex_cf.Thm_UpperTheory_T3_hostExOneOf
import Theorems.hex_a6.hex_62.Thm_UpperTheory_T3_hostOfFieldOf
import Theorems.hex_d7.hex_1d.Thm_UpperTheory_T3_supplyOfAdmOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.HC GlobalTheory.EX UpperTheory.Top HostParam.Seam

theorem UpperTheory.Top.hostOfField :
    ∀ eps C0 : ℝ, 0 < eps → eps < 1 / 52 → 1 ≤ C0 → ∃ CT2 C8 c6 Cb x0 : ℝ, C0 ≤ C8 ∧ 0 < c6 ∧ 0 < Cb ∧
    ∀ (s : Scale) (R : Ranks) (H0 : HostAx R.toFrame) (M : ℕ) (Y : ℝ), s.eps = eps → x0 ≤ s.x → RankVal s R →
      s.J ≤ C0 → (R.o : ℝ) ≤ C0 → (H0.QS : ℝ) ≤ C0 * R.n → 0 < M → (M : ℝ) ≤ C0 → H0.QS ∣ Nat.lcm (2 ^ (R.e + 2)) M →
      PairWin s Y → PairGood M eps Y s.x H0.q H0.d → FieldRows H0.toHostRaw ⌊Y ^ (eps / 5)⌋₊ → admitted R H0 →
      ∃ (H : Host R) (q0 : ℕ), H.toHostAx = H0 ∧ H.CT2 = CT2 ∧ HostGood s C8 4 c6 Cb H q0 ∧
        R.toFrame.Shares H.TT (s.x ^ (-1 + s.eps)) := by sorry
