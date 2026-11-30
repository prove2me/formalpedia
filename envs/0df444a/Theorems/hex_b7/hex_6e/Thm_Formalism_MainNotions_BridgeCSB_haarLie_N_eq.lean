-- Prove2me | Theorems.hex_b7.hex_6e.Thm_Formalism_MainNotions_BridgeCSB_haarLie_N_eq
-- name    : Formalism.MainNotions.BridgeCSB.haarLie_N_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:58:19.383061+00:00
-- url     : https://prove2.me/theorems/b76e5112-ba6f-59a7-b994-3f6cd21c6428
-- title:
--   Bridge CSB: haar Lie N eq
-- statement:
--   The Bridge CSB construction uses the haar Lie N eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCSB.lean#L1185-L1205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCSB.lean#L1185-L1205

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.style.haveILetI false
open MeasureTheory Matrix
open scoped ENNReal NNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
open MeasureTheory.Measure

theorem Formalism.MainNotions.BridgeCSB.haarLie_N_eq : ∃ c : ℝ≥0, c ≠ 0 ∧ ∀ κ : ℝ≥0∞, haarLie (Nset k r) κ = κ • (c • nuN k r) := by sorry
