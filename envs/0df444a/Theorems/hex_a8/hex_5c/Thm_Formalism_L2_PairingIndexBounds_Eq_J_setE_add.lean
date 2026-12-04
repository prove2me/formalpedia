-- Prove2me | Theorems.hex_a8.hex_5c.Thm_Formalism_L2_PairingIndexBounds_Eq_J_setE_add
-- name    : Formalism.L2.PairingIndexBounds.Eq.J.setE_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:31:54.140384+00:00
-- url     : https://prove2.me/theorems/a85ccbac-8cf6-5092-b2c1-34476e7e0484
-- title:
--   J: set E add
-- statement:
--   The J construction uses the set E add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/IntegralSquareRoots/OneEntryMem.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/IntegralSquareRoots/OneEntryMem.lean#L41-L44

import Definitions.hex_8e.hex_48.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_ZeroInjectionMemFourthPower
import Definitions.hex_8e.hex_b2.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_OneEntryMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.J
open Formalism.MainNotions Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Eq Formalism.L2.Ker
variable {n : Type} [Fintype n] [DecidableEq n] {N N' : ℕ}
omit [Fintype n] [DecidableEq n]

theorem Formalism.L2.PairingIndexBounds.Eq.J.setE_add (z : n → Fin N' → Fin N → ℂ) (k : Fin N' × Fin N) (w x : n → ℂ) :
    setE z k w + putL n N N' k x = setE z k (w + x) := by sorry
