-- Prove2me | Theorems.hex_5b.hex_14.Thm_GlobalTheory_Mem_FinTranslate_isAutFunSm_rTr_fin
-- name    : GlobalTheory.Mem.FinTranslate.isAutFunSm_rTr_fin
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:57:03.096134+00:00
-- url     : https://prove2.me/theorems/5b14c52d-2a1f-5a87-9c58-53f6bada0666
-- title:
--   Fin Translate: is Aut Fun Sm r Tr fin
-- statement:
--   The Fin Translate construction uses the is Aut Fun Sm r Tr fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SmoothAutomorphicFormRightTranslateFiniteAdelic.lean#L46-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SmoothAutomorphicFormRightTranslateFiniteAdelic.lean#L46-L81

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_b5.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothAutomorphicFormRightTranslateFiniteAdelic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.FinTranslate
open GlobalTheory.PointAtPlaceHom
variable {D : D7} {θ : InfF D} {V : HSp D}

theorem GlobalTheory.Mem.FinTranslate.isAutFunSm_rTr_fin : ∀ (D : D7) (θ : InfF D), IsInfFam θ → ∀ (V : HSp D) (φ : GA D V → ℂ),
    IsAutFunSm θ V φ → ∀ k ∈ GfC V, IsAutFunSm θ V (rTr V k φ) := by sorry
