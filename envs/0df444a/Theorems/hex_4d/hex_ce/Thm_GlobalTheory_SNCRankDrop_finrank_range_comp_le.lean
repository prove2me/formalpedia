-- Prove2me | Theorems.hex_4d.hex_ce.Thm_GlobalTheory_SNCRankDrop_finrank_range_comp_le
-- name    : GlobalTheory.SNCRankDrop.finrank_range_comp_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:01:11.10347+00:00
-- url     : https://prove2.me/theorems/4dce023a-60cd-501b-8888-9325dfdf9556
-- title:
--   SNCRank Drop: finrank range comp le
-- statement:
--   The SNCRank Drop construction uses the finrank range comp le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SncAtlasRankDropPotential.lean#L56-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SncAtlasRankDropPotential.lean#L56-L65

import Mathlib
import Definitions.hex_1a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSNCAtlasOfIsEmpty
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_e0.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncAtlasRankDropPotential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt GlobalTheory.SNCComp
open scoped ENNReal
open GlobalTheory GlobalTheory.SNCRankDrop
open Filter Topology

theorem GlobalTheory.SNCRankDrop.finrank_range_comp_le {E E' F G : Type} [AddCommGroup E] [AddCommGroup E'] [AddCommGroup F]
    [AddCommGroup G] [Module ℂ E] [Module ℂ E'] [Module ℂ F] [Module ℂ G] [Module.Finite ℂ F]
    (T : F →ₗ[ℂ] G) (D : E' →ₗ[ℂ] F) (I : E →ₗ[ℂ] E') (K : Submodule ℂ E')
    (hK : ∀ x, I x ∈ K) :
    Module.finrank ℂ (LinearMap.range (T ∘ₗ D ∘ₗ I)) ≤
      Module.finrank ℂ (LinearMap.range (D ∘ₗ K.subtype)) := by sorry
