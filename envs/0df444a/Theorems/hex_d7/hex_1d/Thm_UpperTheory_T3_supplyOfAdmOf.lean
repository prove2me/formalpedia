-- Prove2me | Theorems.hex_d7.hex_1d.Thm_UpperTheory_T3_supplyOfAdmOf
-- name    : UpperTheory.T3.supplyOfAdmOf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:06:37.252184+00:00
-- url     : https://prove2.me/theorems/d71df4d7-c83e-5d66-89f1-72c5b131bb98
-- title:
--   T3: supply Of Adm Of
-- statement:
--   The T3 construction uses the supply Of Adm Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ShortNorms/supplyOfAdmOf.lean#L13-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ShortNorms/supplyOfAdmOf.lean#L13-L135

import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_d1.hex_2a.Def_Development_AutomorphicArithmetic_CharacterBoxes_Imports
import Definitions.hex_69.hex_88.Def_Development_AutomorphicArithmetic_CharacterBoxes_WinPairs
import Definitions.hex_24.hex_fb.Def_Development_AutomorphicArithmetic_CharacterBoxes_FieldChi
import Definitions.hex_b1.hex_50.Def_Development_AutomorphicArithmetic_CharacterBoxes_IsChiField
import Definitions.hex_56.hex_c8.Def_Development_AutomorphicArithmetic_CharacterBoxes_BoundedTw
import Definitions.hex_ce.hex_51.Def_Development_AutomorphicArithmetic_CharacterBoxes_PairHyp
import Definitions.hex_d1.hex_01.Def_Development_AutomorphicArithmetic_CharacterBoxes_EventuallyRankLeRpowOfLtOneDivFiftytwo
import Definitions.hex_25.hex_fa.Def_Development_AutomorphicArithmetic_MeanSquareBounds_pairEx
import Definitions.hex_11.hex_d1.Def_Development_AutomorphicArithmetic_ShortNorms_supplyOfAdmOf
import Theorems.hex_3b.hex_29.Thm_QH_pairEx

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.HC GlobalTheory.EX UpperTheory.Top HostParam.Seam

theorem UpperTheory.T3.supplyOfAdmOf :
    (∀ eps C0 : ℝ, 0 < eps → eps < 1 / 52 → 1 ≤ C0 → ∃ CT2 C8 c6 Cb x0 : ℝ, C0 ≤ C8 ∧ 0 < c6 ∧ 0 < Cb ∧
      ∀ (s : Scale) (R : Ranks) (H0 : HostAx R.toFrame) (M : ℕ) (Y : ℝ), s.eps = eps → x0 ≤ s.x → RankVal s R →
        s.J ≤ C0 → (R.o : ℝ) ≤ C0 → (H0.QS : ℝ) ≤ C0 * R.n → 0 < M → (M : ℝ) ≤ C0 → H0.QS ∣ Nat.lcm (2 ^ (R.e + 2)) M →
        PairWin s Y → PairGood M eps Y s.x H0.q H0.d → FieldRows H0.toHostRaw ⌊Y ^ (eps / 5)⌋₊ → admitted R H0 →
        ∃ (H : Host R) (q0 : ℕ), H.toHostAx = H0 ∧ H.CT2 = CT2 ∧ HostGood s C8 4 c6 Cb H q0 ∧
          R.toFrame.Shares H.TT (s.x ^ (-1 + s.eps))) → ∀ ψ : PChar, VWinAt ψ 401 →
      (∀ eps : ℝ, 0 < eps → eps < 1 / 52 → ∃ x0 : ℝ, ∀ (s : Scale) (φ : Frame) (H0 : HostAx φ), s.eps = eps → x0 ≤ s.x →
        s.x ^ (2 + 8 * eps) ≤ (φ.ord : ℝ) → (φ.ord : ℝ) ≤ 2 * s.x ^ (2 + 8 * eps) → φ.o = (Level.cyc ψ).o → KerChi ψ H0.toHostRaw →
        ∃ (R : Ranks) (h : R.toFrame = φ), RankVal s R ∧ admitted R (h ▸ H0)) →
      HostExW (3 / 2) (fun _ s R H _ => EAtH (Level.cyc ψ) H.toHostRaw H.TT s.x s.eps 4 ∧ VVle H.E R.t (Real.sqrt s.b)) := by sorry
