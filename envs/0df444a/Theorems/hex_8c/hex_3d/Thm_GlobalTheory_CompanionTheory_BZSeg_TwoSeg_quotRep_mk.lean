-- Prove2me | Theorems.hex_8c.hex_3d.Thm_GlobalTheory_CompanionTheory_BZSeg_TwoSeg_quotRep_mk
-- name    : GlobalTheory.CompanionTheory.BZSeg.TwoSeg.quotRep_mk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:31:20.908794+00:00
-- url     : https://prove2.me/theorems/8c3dc1be-4cdf-5bb5-8050-2a38a73b607e
-- title:
--   Two Seg: quot Rep mk
-- statement:
--   The Two Seg construction uses the quot Rep mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwoSegmentNongenericQuotient.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwoSegmentNongenericQuotient.lean#L28-L30

import Mathlib
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Definitions.hex_7c.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwKerWhitCharReflect
import Definitions.hex_34.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwoSegmentNongenericQuotient
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZSeg GlobalTheory.CompanionTheory.BZSeg.TwoSeg
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {N : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.CompanionTheory.BZSeg.TwoSeg.quotRep_mk (π : Representation ℂ (GL (Fin N) k) V) (σ : Representation ℂ (GL (Fin N) k) W)
    (f : σ.IntertwiningMap π) (g : GL (Fin N) k) (v : V) :
    quotRep π σ f g ((LinearMap.range f.toLinearMap).mkQ v) = (LinearMap.range f.toLinearMap).mkQ (π g v) := by sorry

attribute [defeq] GlobalTheory.CompanionTheory.BZSeg.TwoSeg.quotRep_mk
