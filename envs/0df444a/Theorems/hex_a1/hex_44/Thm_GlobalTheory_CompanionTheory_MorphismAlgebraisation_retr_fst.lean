-- Prove2me | Theorems.hex_a1.hex_44.Thm_GlobalTheory_CompanionTheory_MorphismAlgebraisation_retr_fst
-- name    : GlobalTheory.CompanionTheory.MorphismAlgebraisation.retr_fst
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:03:18.825053+00:00
-- url     : https://prove2.me/theorems/a14414cb-b7ba-4f2f-8169-8ca6c337e3db
-- title:
--   Morphism Algebraisation: retr fst
-- statement:
--   The Morphism Algebraisation construction uses the retr fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalMorphismExistence.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalMorphismExistence.lean#L27-L28

import Mathlib
import Definitions.hex_0b.hex_98.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FormalAlgebraisation_GEClosedProj
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_34.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalMorphismExistence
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out PositivityTheory.FormalThickening
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MorphismAlgebraisation
variable {S Se X Z Y : Scheme.{0}} (hX : X ⟶ S) (hZ : Z ⟶ S) (t : Se ⟶ S) {b : Y ⟶ X} {y : Y ⟶ Se}

theorem GlobalTheory.CompanionTheory.MorphismAlgebraisation.retr_fst (h : IsPullback b y hX t) :
    retr hX hZ t h ≫ b = pullback.fst _ t ≫ pullback.fst hX hZ := by sorry
