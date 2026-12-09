-- Prove2me | Theorems.hex_d6.hex_b7.Thm_GlobalTheory_ProjDrop_exists_transcendental
-- name    : GlobalTheory.ProjDrop.exists_transcendental
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T18:22:36.888145+00:00
-- url     : https://prove2.me/theorems/d6b7f316-36f0-522d-82da-6e6fb7ce42f9
-- title:
--   Proj Drop: exists transcendental
-- statement:
--   The Proj Drop construction uses the exists transcendental property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTwoEmbeddingsOfTranscendental.lean#L67-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTwoEmbeddingsOfTranscendental.lean#L67-L92

import Mathlib
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_95.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimensionOfDominantFlatCover
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_12.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTwoEmbeddingsOfTranscendental
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt GlobalTheory.CovTop
open GlobalTheory GlobalTheory.ProjDrop
open IntermediateField

theorem GlobalTheory.ProjDrop.exists_transcendental (F K : Type) [Field F] [Field K] [Algebra F K]
    [Algebra.EssFiniteType F K] (h : Module.finrank F K = 0) :
    ∃ (M : IntermediateField F K) (t : K), Transcendental M t ∧ Module.Finite M⟮t⟯ K := by sorry
