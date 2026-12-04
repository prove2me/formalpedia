-- Prove2me | Theorems.hex_8e.hex_14.Thm_Formalism_L2_SG_Pf_UnipB_intDiv_sum
-- name    : Formalism.L2.SG.Pf.UnipB.intDiv_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T14:10:59.380395+00:00
-- url     : https://prove2.me/theorems/8e141e44-d2d0-5c8d-92e2-e28d8678acbb
-- title:
--   Unip B: int Div sum
-- statement:
--   The Unip B construction uses the int Div sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/UnipRat.lean#L91-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/UnipRat.lean#L91-L93

import Mathlib
import Definitions.hex_8d.hex_6d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipReal
import Definitions.hex_09.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipRat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.UnipB
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip
variable {E : Type*} [Field E] [NumberField E] [StarRing E]
variable {α β γ : Type*} [Fintype β]

theorem Formalism.L2.SG.Pf.UnipB.intDiv_sum {ι : Type*} {s : Finset ι} {c : ℕ} {M : ι → Matrix α β E} (h : ∀ i ∈ s, IntDiv c (M i)) :
    IntDiv c (∑ i ∈ s, M i) := by sorry
