-- Prove2me | Theorems.hex_4b.hex_27.Thm_GlobalTheory_CompanionTheory_CTFin_Slice1_fd_span_of_forall_mem
-- name    : GlobalTheory.CompanionTheory.CTFin.Slice1.fd_span_of_forall_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:17:33.404904+00:00
-- url     : https://prove2.me/theorems/4b27df07-069f-59e0-89fb-fae08cc5807b
-- title:
--   Slice1: fd span of forall mem
-- statement:
--   The Slice1 construction uses the fd span of forall mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CommuteRtOfMemZalg.lean#L180-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CommuteRtOfMemZalg.lean#L180-L198

import Mathlib
import Definitions.hex_30.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneMemGoodCT
import Definitions.hex_1f.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimCoefficientsFiniteDetermining
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_fb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteCapOfCommuteEop
import Definitions.hex_b8.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteRtOfMemZalg
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin GlobalTheory.CompanionTheory.CTFin.Slice1
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.CompanionTheory.CTFin.Slice1.fd_span_of_forall_mem {K X : Type} (C : Submodule ℂ (K → ℂ)) [FiniteDimensional ℂ C] (f : K → X → ℂ)
    (hf : ∀ x, (fun k => f k x) ∈ C) : FiniteDimensional ℂ (Submodule.span ℂ (Set.range f)) := by sorry
