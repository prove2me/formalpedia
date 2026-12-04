-- Prove2me | Theorems.hex_65.hex_05.Thm_Formalism_L2_SG_Pf_UnipB_intDiv_conjTranspose
-- name    : Formalism.L2.SG.Pf.UnipB.intDiv_conjTranspose
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T14:07:29.494825+00:00
-- url     : https://prove2.me/theorems/65053ae2-9519-55d2-a69b-6ad9ffc9fed0
-- title:
--   Unip B: int Div conj Transpose
-- statement:
--   The Unip B construction uses the int Div conj Transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/UnipRat.lean#L73-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/UnipRat.lean#L73-L79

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

theorem Formalism.L2.SG.Pf.UnipB.intDiv_conjTranspose (hst : ∀ a : E, IsIntegral ℤ a → IsIntegral ℤ (star a)) {c : ℕ} {M : Matrix α β E}
    (hM : IntDiv c M) : IntDiv c Mᴴ := by sorry
