-- Prove2me | Theorems.hex_76.hex_7d.Thm_FreeSingleHomotopyEquivDiscreteChains_UpperTheory_Dv_ConeB_dense_ne_zero
-- name    : FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB.dense_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:02:14.050465+00:00
-- url     : https://prove2.me/theorems/767d6ab7-44d7-4b28-9a8c-5dd11a5451d7
-- title:
--   Cone B: dense ne zero
-- statement:
--   The Cone B construction uses the dense ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ConeBDefs.lean#L85-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ConeBDefs.lean#L85-L89

import Mathlib
import Definitions.hex_20.hex_ec.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open FreeSingleHomotopyEquivDiscreteChains FreeSingleHomotopyEquivDiscreteChains.UpperTheory FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB
open MeasureTheory
variable {ι : Type} [Fintype ι]
omit [Fintype ι]

theorem FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB.dense_ne_zero : Dense {s : ι → ℂ | ∀ w, s w ≠ 0} := by sorry
