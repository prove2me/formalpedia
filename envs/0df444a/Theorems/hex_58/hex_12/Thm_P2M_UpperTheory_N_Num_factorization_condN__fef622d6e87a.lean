-- Prove2me | Theorems.hex_58.hex_12.Thm_P2M_UpperTheory_N_Num_factorization_condN__fef622d6e87a
-- name    : P2M_UpperTheory_N_Num_factorization_condN__fef622d6e87a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:25:02.287771+00:00
-- url     : https://prove2.me/theorems/5812a3b7-8cf3-43b1-920d-1f5f64ef42af
-- title:
--   P2 M Upper Theory N Num factorization cond N  fef622d6e87a: P2 M Upper Theory N Num factorization cond N  fef622d6e87a
-- statement:
--   The P2 M Upper Theory N Num factorization cond N  fef622d6e87a construction uses the P2 M Upper Theory N Num factorization cond N  fef622d6e87a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/NumCost.lean#L45-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/NumCost.lean#L45-L52

import Mathlib
import Definitions.hex_2e.hex_ba.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumParameters
import Definitions.hex_d5.hex_cf.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumBounds
import Definitions.hex_3f.hex_65.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumCost
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism Formalism.BasicNotions
open UpperTheory UpperTheory.N UpperTheory.N.Num
variable {D : D7}

theorem P2M_UpperTheory_N_Num_factorization_condN__fef622d6e87a (D : D7) {l : ℕ} (hq : l ≠ D.host.q) (hd : l ≠ D.host.d) :
    D.host.condN.factorization l = D.host.QS.factorization l := by sorry

alias «UpperTheory».«N».«Num».«factorization_condN'» := P2M_UpperTheory_N_Num_factorization_condN__fef622d6e87a
