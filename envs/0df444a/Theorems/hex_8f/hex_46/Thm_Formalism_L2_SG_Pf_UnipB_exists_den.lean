-- Prove2me | Theorems.hex_8f.hex_46.Thm_Formalism_L2_SG_Pf_UnipB_exists_den
-- name    : Formalism.L2.SG.Pf.UnipB.exists_den
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T14:07:01.641153+00:00
-- url     : https://prove2.me/theorems/8f4691e8-be9b-5f65-bd59-b662e6b56cc0
-- title:
--   Unip B: exists den
-- statement:
--   The Unip B construction uses the exists den property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/UnipRat.lean#L95-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/UnipRat.lean#L95-L115

import Mathlib
import Definitions.hex_8d.hex_6d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipReal
import Definitions.hex_09.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipRat
import Theorems.hex_31.hex_a9.Thm_Formalism_MainNotions_BridgeLemma_exists_den
import Theorems.hex_d8.hex_65.Thm_PI_WAU_exists_den
import Theorems.hex_24.hex_a2.Thm_ReciprocityTheory_Gal_exists_den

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

theorem Formalism.L2.SG.Pf.UnipB.exists_den [Fintype α] (hm : ∀ x : E, ∃ m : ℤ, m ≠ 0 ∧ IsIntegral ℤ ((m : E) * x)) (A : Matrix α β E) :
    ∃ d : ℕ, 0 < d ∧ IntDiv 1 ((d : E) • A) := by sorry
