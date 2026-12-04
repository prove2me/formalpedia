-- Prove2me | Theorems.hex_68.hex_fc.Thm_Formalism_L2_SG_Pf_UnipB_sum_kap
-- name    : Formalism.L2.SG.Pf.UnipB.sum_kap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T12:46:51.008809+00:00
-- url     : https://prove2.me/theorems/68fc04f3-1cab-50bd-aca2-dc4db9ddcdb6
-- title:
--   Unip B: sum kap
-- statement:
--   The Unip B construction uses the sum kap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/UnipBasis.lean#L178-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/UnipBasis.lean#L178-L180

import Mathlib
import Definitions.hex_3d.hex_28.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipTool
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
import Definitions.hex_05.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipBasis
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
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.UnipB
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip
variable {D : D7} (X : HidaSetting D)
variable (u : D.what₂.Word)

theorem Formalism.L2.SG.Pf.UnipB.sum_kap {M : Type*} [AddCommMonoid M] (g : Kap X → M) :
    ∑ k, g k = ∑ a, g (Sum.inl a) + ∑ i, g (Sum.inr (Sum.inl i)) + ∑ a, g (Sum.inr (Sum.inr a)) := by sorry
