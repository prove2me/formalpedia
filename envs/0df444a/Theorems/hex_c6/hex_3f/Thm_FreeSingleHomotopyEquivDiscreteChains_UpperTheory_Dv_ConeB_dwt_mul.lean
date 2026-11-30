-- Prove2me | Theorems.hex_c6.hex_3f.Thm_FreeSingleHomotopyEquivDiscreteChains_UpperTheory_Dv_ConeB_dwt_mul
-- name    : FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB.dwt_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:02:08.094661+00:00
-- url     : https://prove2.me/theorems/c63f64f3-9e9a-4660-ac21-4fb4eb8511e8
-- title:
--   Cone B: dwt mul
-- statement:
--   The Cone B construction uses the dwt mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ConeBDefs.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ConeBDefs.lean#L42-L44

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

theorem FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB.dwt_mul (κ : ι → ℤ) (e : ℕ) (s t : ι → ℂ) : dwt κ e (s * t) = dwt κ e s * dwt κ e t := by sorry
