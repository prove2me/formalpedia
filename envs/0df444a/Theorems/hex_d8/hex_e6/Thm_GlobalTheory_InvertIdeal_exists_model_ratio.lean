-- Prove2me | Theorems.hex_d8.hex_e6.Thm_GlobalTheory_InvertIdeal_exists_model_ratio
-- name    : GlobalTheory.InvertIdeal.exists_model_ratio
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:21:14.181065+00:00
-- url     : https://prove2.me/theorems/d8e67595-f443-5633-a39a-658c8268c226
-- title:
--   Invert Ideal: exists model ratio
-- statement:
--   The Invert Ideal construction uses the exists model ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsModelRefinementGenerating.lean#L155-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsModelRefinementGenerating.lean#L155-L196

import Mathlib
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_ee.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimEqSucc
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_da.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelRefinementGenerating
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_3d.hex_ae.Thm_GlobalTheory_IsAffineQuotient_isIntegral
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_13.hex_64.Thm_GlobalTheory_TrueGeo_SmallSec_j_gen_specializes
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CechPic
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.LineNorm GlobalTheory.TrueGeo.SmallSec
open GlobalTheory GlobalTheory.InvertIdeal
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.InvertIdeal.exists_model_ratio {Y : Var F} (M : TrueGeo.Model Y) (E : Y.Dv) {n : ℕ} (w : Fin (n + 1) → Y.H0 E)
    (hw : ∀ x, ∃ a, E.GeneratesAt x (w a : Y.Fn)) :
    ∃ (N : TrueGeo.Model Y) (π : N.X ⟶ M.X), N.j ≫ π = M.j ∧ π ≫ M.p = N.p ∧ haveI := N.ar.isIntegral
      ∀ x : N.X, ∃ a, (w a : Y.Fn) ≠ 0 ∧ ∀ b, ∃ g, RegAt x g ∧ fnMap N.j (j_gen_specializes N) g * w a = w b := by sorry
