-- Prove2me | Theorems.hex_d3.hex_b0.Thm_P2M_Formalism_MainNotions_BridgeCSB_continuous_unrealify__39f9a65fd8bf
-- name    : P2M_Formalism_MainNotions_BridgeCSB_continuous_unrealify__39f9a65fd8bf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:59:18.260229+00:00
-- url     : https://prove2.me/theorems/d3b05a07-7e1f-534e-9fdb-4745344deeb9
-- title:
--   P2 M Formalism Main Notions Bridge CSB continuous unrealify  39f9a65fd8bf: P2 M Formalism Main Notions Bridge CSB continuous unrealify  39f9a65fd8bf
-- statement:
--   The P2 M Formalism Main Notions Bridge CSB continuous unrealify  39f9a65fd8bf construction uses the P2 M Formalism Main Notions Bridge CSB continuous unrealify  39f9a65fd8bf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCSB.lean#L1109-L1120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCSB.lean#L1109-L1120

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

theorem P2M_Formalism_MainNotions_BridgeCSB_continuous_unrealify__39f9a65fd8bf (m : ℕ) : Continuous (unrealify (m := m)) := by sorry

alias «Formalism».«MainNotions».«BridgeCSB».«continuous_unrealify'» := P2M_Formalism_MainNotions_BridgeCSB_continuous_unrealify__39f9a65fd8bf
