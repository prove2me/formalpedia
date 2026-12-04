-- Prove2me | Theorems.hex_d3.hex_b1.Thm_GlobalTheory_CompanionTheory_ZalgCentral_Zalg_mul_lie
-- name    : GlobalTheory.CompanionTheory.ZalgCentral.Zalg_mul_lie
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:47:48.617185+00:00
-- url     : https://prove2.me/theorems/d3b121b9-068f-5aee-abe4-b40e5241a68e
-- title:
--   Zalg Central: Zalg mul lie
-- statement:
--   The Zalg Central construction uses the Zalg mul lie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CenterCommutesLieAction.lean#L11-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CenterCommutesLieAction.lean#L11-L25

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_fb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteCapOfCommuteEop
import Definitions.hex_92.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CenterCommutesLieAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ZalgCentral

theorem GlobalTheory.CompanionTheory.ZalgCentral.Zalg_mul_lie : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (z : Module.End ℂ (Sm E a)),
    z ∈ Zalg E a → ∀ X, z * lie E a X = lie E a X * z := by sorry
