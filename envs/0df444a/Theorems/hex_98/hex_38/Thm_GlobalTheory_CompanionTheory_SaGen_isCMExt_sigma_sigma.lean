-- Prove2me | Theorems.hex_98.hex_38.Thm_GlobalTheory_CompanionTheory_SaGen_isCMExt_sigma_sigma
-- name    : GlobalTheory.CompanionTheory.SaGen.isCMExt_sigma_sigma
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:17:49.848385+00:00
-- url     : https://prove2.me/theorems/9838f536-b653-5bff-a850-0e158d3e8ca9
-- title:
--   Sa Gen: is CMExt sigma sigma
-- statement:
--   The Sa Gen construction uses the is CMExt sigma sigma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OrthogonalBasisBaseChange.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OrthogonalBasisBaseChange.lean#L13-L17

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_8c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsOrthogonalBasisDotProductApplyEq
import Definitions.hex_85.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrthogonalBasisBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen

theorem GlobalTheory.CompanionTheory.SaGen.isCMExt_sigma_sigma {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} (h : IsCMExt F E σ) (t : E) : σ (σ t) = t := by sorry
