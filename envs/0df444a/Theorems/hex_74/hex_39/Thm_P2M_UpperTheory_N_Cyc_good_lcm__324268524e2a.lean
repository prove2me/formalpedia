-- Prove2me | Theorems.hex_74.hex_39.Thm_P2M_UpperTheory_N_Cyc_good_lcm__324268524e2a
-- name    : P2M_UpperTheory_N_Cyc_good_lcm__324268524e2a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:23:15.565733+00:00
-- url     : https://prove2.me/theorems/74392c85-be64-48c4-90ed-5359a4e91919
-- title:
--   P2 M Upper Theory N Cyc good lcm  324268524e2a: P2 M Upper Theory N Cyc good lcm  324268524e2a
-- statement:
--   The P2 M Upper Theory N Cyc good lcm  324268524e2a construction uses the P2 M Upper Theory N Cyc good lcm  324268524e2a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/FiniteRoots.lean#L93-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/FiniteRoots.lean#L93-L100

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_5f.hex_4e.Def_Development_AutomorphicArithmetic_ResidueCharacters_FiniteRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Polynomial
open UpperTheory UpperTheory.N UpperTheory.N.Cyc
variable {l : ℕ} [Fact l.Prime]

theorem P2M_UpperTheory_N_Cyc_good_lcm__324268524e2a {N : ℕ} (hN : 0 < N) (h2 : l = 2 → 4 ∣ N) (LL : FinExt l)
    (hLL : ∀ x : Om l, x ^ Nat.lcm l N = 1 → x ∈ LL.1) :
    Good (Kc l (Nat.lcm l N) (lcm_pos hN)) (max 1 (N.factorization l)) LL := by sorry

alias «UpperTheory».«N».«Cyc».«good_lcm'» := P2M_UpperTheory_N_Cyc_good_lcm__324268524e2a
