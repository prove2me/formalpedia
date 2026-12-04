-- Prove2me | Theorems.hex_52.hex_b3.Thm_GlobalTheory_CompanionTheory_Frob_frobMap_one
-- name    : GlobalTheory.CompanionTheory.Frob.frobMap_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:59:54.730995+00:00
-- url     : https://prove2.me/theorems/52b3e1b9-af3a-5ede-a093-2e2d36fa2f2b
-- title:
--   Frob: frob Map one
-- statement:
--   The Frob construction uses the frob Map one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvalMapLaw.lean#L79-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvalMapLaw.lean#L79-L85

import Mathlib
import Definitions.hex_65.hex_96.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PrincipalSeriesSupport_PrinSeriesWord
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_2d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionPreservesSubquotient
import Definitions.hex_48.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMapLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult GlobalTheory.SmGL.Exponents
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Frob
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {a b : ℕ} {V W W' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup W'] [Module ℂ W']

theorem GlobalTheory.CompanionTheory.Frob.frobMap_one {π : Representation ℂ (GL (Fin (a + b)) k) V} (hs : IsSmooth π)
    {σ : Representation ℂ (GL (Fin a) k) W} {ρ : Representation ℂ (GL (Fin b) k) W'}
    (φ : (jac₂ (stdSum (rfl : a + b = a + b)) π).IntertwiningMap (extTensor σ ρ)) (v : V) :
    (frobMap hs φ v).1.1 1 = φ (Submodule.Quotient.mk v) := by sorry
