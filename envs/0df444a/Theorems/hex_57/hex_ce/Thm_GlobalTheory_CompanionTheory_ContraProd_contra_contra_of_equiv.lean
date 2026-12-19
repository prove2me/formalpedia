-- Prove2me | Theorems.hex_57.hex_ce.Thm_GlobalTheory_CompanionTheory_ContraProd_contra_contra_of_equiv
-- name    : GlobalTheory.CompanionTheory.ContraProd.contra_contra_of_equiv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T00:16:27.271483+00:00
-- url     : https://prove2.me/theorems/57ceca33-36e7-57d8-bb30-6d77709fa76c
-- title:
--   Contra Prod: contra contra of equiv
-- statement:
--   The Contra Prod construction uses the contra contra of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DoubleContragredientOfInducedProduct.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DoubleContragredientOfInducedProduct.lean#L15-L20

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

theorem GlobalTheory.CompanionTheory.ContraProd.contra_contra_of_equiv {G V W U : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
    {σ : Representation ℂ G V} {τ : Representation ℂ G W} {υ : Representation ℂ G U}
    (E₁ : (contra σ).Equiv τ) (E₂ : (contra τ).Equiv υ) (E₃ : υ.Equiv σ) :
    Nonempty ((contra (contra σ)).Equiv σ) := by sorry
