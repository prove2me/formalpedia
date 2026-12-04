-- Prove2me | Theorems.hex_a4.hex_13.Thm_GlobalTheory_CompanionTheory_Hodge_DimShift_nonempty_iso_h1
-- name    : GlobalTheory.CompanionTheory.Hodge.DimShift.nonempty_iso_h1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:59:54.450912+00:00
-- url     : https://prove2.me/theorems/a4132c7b-335e-5b08-a112-8c4a4096dc2f
-- title:
--   Dim Shift: nonempty iso h1
-- statement:
--   The Dim Shift construction uses the nonempty iso h1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NaturalDegreeZeroHomologyIso.lean#L89-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NaturalDegreeZeroHomologyIso.lean#L89-L117

import Mathlib
import Definitions.hex_d3.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CubeResApply
import Definitions.hex_72.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NaturalDegreeZeroHomologyIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.CompanionTheory.Hodge.Nerve
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge GlobalTheory.CompanionTheory.Hodge.DimShift
variable {R : Type} [CommRing R]

theorem GlobalTheory.CompanionTheory.Hodge.DimShift.nonempty_iso_h1 {S₁ S₂ : ShortComplex (CochainComplex (ModuleCat.{0} R) ℕ)}
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact)
    (z₁ : IsZero (S₁.X₂.homology 1)) (z₂ : IsZero (S₂.X₂.homology 1))
    (eI : S₁.X₂.homology 0 ≅ S₂.X₂.homology 0) (eQ : S₁.X₃.homology 0 ≅ S₂.X₃.homology 0)
    (w : HomologicalComplex.homologyMap S₁.g 0 ≫ eQ.hom =
      eI.hom ≫ HomologicalComplex.homologyMap S₂.g 0) :
    Nonempty (S₁.X₁.homology 1 ≅ S₂.X₁.homology 1) := by sorry
