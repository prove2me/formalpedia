-- Prove2me | Theorems.hex_9b.hex_fb.Thm_GlobalTheory_EtaleComplexPoints_encard_complexPoints_eq_rank
-- name    : GlobalTheory.EtaleComplexPoints.encard_complexPoints_eq_rank
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:30:43.548125+00:00
-- url     : https://prove2.me/theorems/9bfb3a1a-0d74-5df5-972e-4803a1bd945a
-- title:
--   Etale Complex Points: encard complex Points eq rank
-- statement:
--   The Etale Complex Points construction uses the encard complex Points eq rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EncardComplexPointsFiniteEtaleFreeEqRank.lean#L10-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EncardComplexPointsFiniteEtaleFreeEqRank.lean#L10-L32

import Mathlib
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodCover
import Definitions.hex_dd.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_NatCardAlgHomEqFinrankOfIsReducedOfIsFractionRin
import Definitions.hex_66.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EncardComplexPointsFiniteEtaleFreeEqRank
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Points
open scoped TensorProduct
open GlobalTheory GlobalTheory.EtaleComplexPoints

theorem GlobalTheory.EtaleComplexPoints.encard_complexPoints_eq_rank : ∀ {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (δ : ℕ), f.Etale → f.Finite → (letI := f.toAlgebra; Module.Free A B ∧ Module.finrank A B = δ) → ∀ φ : A →+* ℂ, {ψ : B →+* ℂ | ψ.comp f = φ}.encard = (δ : ℕ∞) := by sorry
