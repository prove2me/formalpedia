-- Prove2me | Theorems.hex_9e.hex_58.Thm_UpperTheory_N_Cyc_Ks_eq
-- name    : UpperTheory.N.Cyc.Ks_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:25:13.971942+00:00
-- url     : https://prove2.me/theorems/9e580c11-58c2-4349-a25d-638554aeed2a
-- title:
--   Cyc: Ks eq
-- statement:
--   The Cyc construction uses the Ks eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/FiniteRoots.lean#L44-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/FiniteRoots.lean#L44-L73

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

theorem UpperTheory.N.Cyc.Ks_eq {M M' s : ℕ} (hM : 0 < M) (hM' : M = l ^ s * M') (hl : ¬ l ∣ M') :
    Ks (Kc l M hM) s = (Kc l M hM).1 := by sorry
