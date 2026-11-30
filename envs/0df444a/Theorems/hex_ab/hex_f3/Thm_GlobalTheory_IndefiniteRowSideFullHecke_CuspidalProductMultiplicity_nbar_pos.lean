-- Prove2me | Theorems.hex_ab.hex_f3.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CuspidalProductMultiplicity_nbar_pos
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.CuspidalProductMultiplicity.nbar_pos
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:06:05.425714+00:00
-- url     : https://prove2.me/theorems/abf3312f-99c8-590e-a1ad-5c633c550b13
-- title:
--   Cuspidal Product Multiplicity: nbar pos
-- statement:
--   The Cuspidal Product Multiplicity construction uses the nbar pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/CuspidalProductMultiplicity.lean#L64-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/CuspidalProductMultiplicity.lean#L64-L70

import Mathlib
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_Divisibility_GoodPartHermitianSpec
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalProductMultiplicity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.CuspidalProductMultiplicity
open Formalism.L2.DIV NumberField
variable {E : Type} [Field E] [NumberField E]
open NumberField
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.IndefiniteRowSideFullHecke.CuspidalProductMultiplicity.nbar_pos (Pg : Finset (_root_.Formalism.L2.DIV.Pl E)) (k : ℕ) :
    0 < _root_.GlobalTheory.IndefiniteRowSideFullHecke.CuspidalProductMultiplicity.nbar Pg k := by sorry
