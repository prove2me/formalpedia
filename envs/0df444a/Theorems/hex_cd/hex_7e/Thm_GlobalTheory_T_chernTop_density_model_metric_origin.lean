-- Prove2me | Theorems.hex_cd.hex_7e.Thm_GlobalTheory_T_chernTop_density_model_metric_origin
-- name    : GlobalTheory.T.chernTop_density_model_metric_origin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T01:09:17.539875+00:00
-- url     : https://prove2.me/theorems/cd7ea270-1ab6-5af2-8be6-b330887319db
-- title:
--   T: chern Top density model metric origin
-- statement:
--   The T construction uses the chern Top density model metric origin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernTopDensityModelMetricOriginStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernTopDensityModelMetricOriginStatement.lean#L11-L12

import Mathlib
import Definitions.hex_ee.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernTopDensityModelMetricOrigin
import Mathlib
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_95.hex_28.Def_Formalism_DegreeFormula_Statement
import Definitions.hex_ec.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurePreservingCompEquiv
import Definitions.hex_ad.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernTopDensityModelMetricOriginStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.DegreeFormula
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.chernTop_density_model_metric_origin : ∀ (ι : Type) [Fintype ι] (p q n : ℕ) (h : Fintype.card (ι × Fin p × Fin q) = n), GlobalTheory.GoodMetric.chernTop (m := fun _ : ι => p) (∏ τ : ι, (MvPolynomial.C ((-1 : ℝ) ^ p) * MvPolynomial.X (τ, p)) ^ q) (fun u τ => Matrix.transpose (hP (unflat (GlobalTheory.UnifDens.flatL h u) τ))⁻¹) 0 = GlobalTheory.TrueCx.grassConst p q ^ Fintype.card ι := by sorry
