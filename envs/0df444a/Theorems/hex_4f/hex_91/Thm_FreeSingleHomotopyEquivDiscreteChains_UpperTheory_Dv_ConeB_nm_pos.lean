-- Prove2me | Theorems.hex_4f.hex_91.Thm_FreeSingleHomotopyEquivDiscreteChains_UpperTheory_Dv_ConeB_nm_pos
-- name    : FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB.nm_pos
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:01:38.848951+00:00
-- url     : https://prove2.me/theorems/4f91f2f7-5cbf-49fb-a8e3-ef1bb7daa52c
-- title:
--   Cone B: nm pos
-- statement:
--   The Cone B construction uses the nm pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ConeBDefs.lean#L46-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ConeBDefs.lean#L46-L47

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

theorem FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB.nm_pos {y : ι → ℂ} (hy : ∀ w, y w ≠ 0) : 0 < nm y := by sorry
