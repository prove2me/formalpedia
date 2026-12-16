-- Prove2me | Theorems.hex_59.hex_09.Thm_GlobalTheory_CoverRead_Cover_exists_pinned_dom
-- name    : GlobalTheory.CoverRead.Cover.exists_pinned_dom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:24:58.37034+00:00
-- url     : https://prove2.me/theorems/5909fa58-9532-58ae-86bf-4a123bb46837
-- title:
--   Cover: exists pinned dom
-- statement:
--   The Cover construction uses the exists pinned dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UniformisedLevelCoverExistsConstantsDominantWeig.lean#L18-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UniformisedLevelCoverExistsConstantsDominantWeig.lean#L18-L38

import Mathlib
import Definitions.hex_1c.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IntFormsSubset
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_d1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnitConstantCoverPullbackReadingStatement
import Definitions.hex_19.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoverComponentOverBaseComponentRationalIsometryStatement
import Definitions.hex_b2.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UniformisedLevelCoverExistsConstantsDominantWeig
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
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.CoverRead GlobalTheory.Member GlobalTheory.CompRat GlobalTheory.FinalJoin
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.CoverRead GlobalTheory.CoverRead.Cover

theorem GlobalTheory.CoverRead.Cover.exists_pinned_dom : ∀ (D : D7) (T : CoreJ D), LawsJ T → ∀ j, Formalism.L2.Pj.InR D j → ∀ σ : T.Q.c.F →+* ℂ,
    GoodEmb T.Q.c σ → ∀ C : Cover T j σ, C.IsUnif → ∀ n : ℕ, ∃ cc₂ : C.U₂.Comp → ℂ,
      ∀ a : (D.host.E →+* ℂ) × ℕ → ℕ, Dom a n → ({ C with cc₂ := cc₂ } : Cover T j σ).IsPinned a n := by sorry
