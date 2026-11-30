-- Prove2me | Theorems.hex_51.hex_29.Thm_GlobalTheory_projective_of_finite_of_finrank_fiber_eq
-- name    : GlobalTheory.projective_of_finite_of_finrank_fiber_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:39:25.448413+00:00
-- url     : https://prove2.me/theorems/512934ed-4d50-553e-a1d3-15ea9a049fc8
-- title:
--   Global Theory: projective of finite of finrank fiber eq
-- statement:
--   The Global Theory construction uses the projective of finite of finrank fiber eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ProjectiveCokerOfIsLocallyConstantFinrankRange.lean#L84-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ProjectiveCokerOfIsLocallyConstantFinrankRange.lean#L84-L90

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module Function Filter Topology
open GlobalTheory
open Semicont
variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

theorem GlobalTheory.projective_of_finite_of_finrank_fiber_eq [IsReduced R] [Module.Finite R M] (ρ : ℕ)
    (h : ∀ p : PrimeSpectrum R,
      finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] M) = ρ) :
    Module.Projective R M ∧ ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = ρ := by sorry
