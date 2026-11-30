-- Prove2me | Theorems.hex_90.hex_bf.Thm_GlobalTheory_CompanionTheory_MorphismAlgebraisation_graph_snd
-- name    : GlobalTheory.CompanionTheory.MorphismAlgebraisation.graph_snd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:04:02.204374+00:00
-- url     : https://prove2.me/theorems/90bfcf05-df94-47d9-a459-7ad996ef7cad
-- title:
--   Morphism Algebraisation: graph snd
-- statement:
--   The Morphism Algebraisation construction uses the graph snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalMorphismExistence.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalMorphismExistence.lean#L54-L56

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

theorem GlobalTheory.CompanionTheory.MorphismAlgebraisation.graph_snd (h : IsPullback b y hX t) (f : Y ⟶ Z) (hf : f ≫ hZ = y ≫ t) :
    graph hX hZ t h f hf ≫ pullback.snd _ t = y := by sorry
