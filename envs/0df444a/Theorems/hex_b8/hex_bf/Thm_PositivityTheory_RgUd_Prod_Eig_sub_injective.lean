-- Prove2me | Theorems.hex_b8.hex_bf.Thm_PositivityTheory_RgUd_Prod_Eig_sub_injective
-- name    : PositivityTheory.RgUd.Prod.Eig.sub_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:36:47.702897+00:00
-- url     : https://prove2.me/theorems/b8bfe8d9-7a47-59a8-93bc-7c9208e23bc5
-- title:
--   Eig: sub injective
-- statement:
--   The Eig construction uses the sub injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CentralProducts/EigenInjectivity/SubInjective.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CentralProducts/EigenInjectivity/SubInjective.lean#L17-L20

import Mathlib
import Definitions.hex_e8.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_TopProdD
import Definitions.hex_4e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralCharacterEqProdSupercuspidalSupport
import Definitions.hex_fc.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductTwoRepsEquivTwoBlockInduction
import Definitions.hex_9c.hex_b1.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_EigenInjectivity_SubInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir.Leib
open scoped TensorProduct
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Prod PositivityTheory.RgUd.Prod.Eig
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem PositivityTheory.RgUd.Prod.Eig.sub_injective (f : Module.End ℂ V) (α : ℂ) (h : ∀ a : V, f a = α • a → a = 0) :
    Function.Injective (f - α • (LinearMap.id : V →ₗ[ℂ] V)) := by sorry
