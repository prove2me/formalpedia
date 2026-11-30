-- Prove2me | Theorems.hex_68.hex_37.Thm_FreeSingleHomotopyEquivDiscreteChains_UpperTheory_Dv_ConeB_nm_mul
-- name    : FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB.nm_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:57:34.248914+00:00
-- url     : https://prove2.me/theorems/68378319-f07f-4bfb-b5b9-b190a643f235
-- title:
--   Cone B: nm mul
-- statement:
--   The Cone B construction uses the nm mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ConeBDefs.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ConeBDefs.lean#L39-L40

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

theorem FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB.nm_mul (s t : ι → ℂ) : nm (s * t) = nm s * nm t := by sorry
