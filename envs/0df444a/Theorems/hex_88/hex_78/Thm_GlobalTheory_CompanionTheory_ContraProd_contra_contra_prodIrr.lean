-- Prove2me | Theorems.hex_88.hex_78.Thm_GlobalTheory_CompanionTheory_ContraProd_contra_contra_prodIrr
-- name    : GlobalTheory.CompanionTheory.ContraProd.contra_contra_prodIrr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T00:16:28.572861+00:00
-- url     : https://prove2.me/theorems/88784823-fc0f-57eb-a321-5738758e5f87
-- title:
--   Contra Prod: contra contra prod Irr
-- statement:
--   The Contra Prod construction uses the contra contra prod Irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DoubleContragredientOfInducedProduct.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DoubleContragredientOfInducedProduct.lean#L29-L34

import Mathlib
import Definitions.hex_3f.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_UnlinkedRealize
import Definitions.hex_7d.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientProductIrreducible
import Definitions.hex_e5.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualClassInvolutive
import Definitions.hex_fe.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmoothContragredientIrreducibleAndReflexive
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_79.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DoubleContragredientOfInducedProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.RgGu
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContraProd
set_option allowUnsafeReducibility true in
@[local instance_reducible]

theorem GlobalTheory.CompanionTheory.ContraProd.contra_contra_prodIrr : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], GlobalTheory.Published.IrreducibleAdmissibleGL → ∀ {h N : ℕ} (x : Fin h → IrrGL k) (hd : ∑ a, (x a).1 = N), Nonempty ((contra (contra (prodIrr x hd))).Equiv (prodIrr x hd)) := by sorry
