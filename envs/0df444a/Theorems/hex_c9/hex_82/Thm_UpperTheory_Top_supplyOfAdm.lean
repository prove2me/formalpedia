-- Prove2me | Theorems.hex_c9.hex_82.Thm_UpperTheory_Top_supplyOfAdm
-- name    : UpperTheory.Top.supplyOfAdm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:00:26.161626+00:00
-- url     : https://prove2.me/theorems/c9826e9d-d1f3-541c-a996-ac4c2228b328
-- title:
--   Top: supply Of Adm
-- statement:
--   The Top construction uses the supply Of Adm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CharacterBoxes/HostOfField.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CharacterBoxes/HostOfField.lean#L17-L23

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

theorem UpperTheory.Top.supplyOfAdm :
    ∀ ψ : PChar, VWinAt ψ 401 →
    (∀ eps : ℝ, 0 < eps → eps < 1 / 52 → ∃ x0 : ℝ, ∀ (s : Scale) (φ : Frame) (H0 : HostAx φ), s.eps = eps → x0 ≤ s.x →
      s.x ^ (2 + 8 * eps) ≤ (φ.ord : ℝ) → (φ.ord : ℝ) ≤ 2 * s.x ^ (2 + 8 * eps) → φ.o = (Level.cyc ψ).o → KerChi ψ H0.toHostRaw →
      ∃ (R : Ranks) (h : R.toFrame = φ), RankVal s R ∧ admitted R (h ▸ H0)) →
    HostExW (3 / 2) (fun _ s R H _ => EAtH (Level.cyc ψ) H.toHostRaw H.TT s.x s.eps 4 ∧ VVle H.E R.t (Real.sqrt s.b)) := by sorry
