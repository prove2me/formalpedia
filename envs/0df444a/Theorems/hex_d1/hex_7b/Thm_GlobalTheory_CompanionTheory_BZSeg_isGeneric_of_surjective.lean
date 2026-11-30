-- Prove2me | Theorems.hex_d1.hex_7b.Thm_GlobalTheory_CompanionTheory_BZSeg_isGeneric_of_surjective
-- name    : GlobalTheory.CompanionTheory.BZSeg.isGeneric_of_surjective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:57:26.834128+00:00
-- url     : https://prove2.me/theorems/d17bd0e8-1ed6-5e3d-b7ef-e18f1f0e430f
-- title:
--   BZSeg: is Generic of surjective
-- statement:
--   The BZSeg construction uses the is Generic of surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GenericCommutationOfReorder.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GenericCommutationOfReorder.lean#L24-L30

import Mathlib
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Definitions.hex_7e.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenericCommutationOfReorder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZSeg
variable {k : Type} [Field k] [TopologicalSpace k] {N : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.CompanionTheory.BZSeg.isGeneric_of_surjective {τ : Representation ℂ (GL (Fin N) k) W} {π : Representation ℂ (GL (Fin N) k) V}
    (q : τ.IntertwiningMap π) (hq : Function.Surjective q) (h : IsGeneric π) : IsGeneric τ := by sorry
