-- Prove2me | Theorems.hex_6a.hex_01.Thm_GlobalTheory_CompanionTheory_IwJac_mem_filt
-- name    : GlobalTheory.CompanionTheory.IwJac.mem_filt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:16:41.002131+00:00
-- url     : https://prove2.me/theorems/6a0134e2-5418-5272-804c-9dbcbafb3243
-- title:
--   Iw Jac: mem filt
-- statement:
--   The Iw Jac construction uses the mem filt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DiagPairs.lean#L59-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DiagPairs.lean#L59-L60

import Mathlib
import Definitions.hex_5b.hex_94.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_PExpbSt
import Definitions.hex_af.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlCasselmanDatum
import Definitions.hex_f4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantOrbit
import Definitions.hex_94.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagPairs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwJac
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ)
variable {k n}

theorem GlobalTheory.CompanionTheory.IwJac.mem_filt {ϖ : kˣ} {x : Fin n → ℤ} {d : ℕ} {g : GL (Fin n) k} :
    g ∈ filt ϖ x d ↔ g ∈ nO k n ∧ Deep ϖ x d g ∧ Deep ϖ x d g⁻¹ := by sorry
