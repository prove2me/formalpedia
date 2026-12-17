-- Prove2me | Theorems.hex_6f.hex_41.Thm_P2M_GlobalTheory_GoodMetric_LinSubst_prod_X_eq_monomial__2b1a167fe166
-- name    : P2M_GlobalTheory_GoodMetric_LinSubst_prod_X_eq_monomial__2b1a167fe166
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:27:25.528085+00:00
-- url     : https://prove2.me/theorems/6f4178b9-93bd-508c-bb53-a4a6050d2ed7
-- title:
--   P2 M Global Theory Good Metric Lin Subst prod X eq monomial  2b1a167fe166: P2 M Global Theory Good Metric Lin Subst prod X eq monomial  2b1a167fe166
-- statement:
--   The P2 M Global Theory Good Metric Lin Subst prod X eq monomial  2b1a167fe166 construction uses the P2 M Global Theory Good Metric Lin Subst prod X eq monomial  2b1a167fe166 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopDegreeFormCoeffLinearSubstEqAbsDetSqMul.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopDegreeFormCoeffLinearSubstEqAbsDetSqMul.lean#L41-L44

import Definitions.hex_e0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultOfNotMem
import Definitions.hex_df.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffLinearSubstEqAbsDetSqMul
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame
open GlobalTheory.PointChern Filter Topology
open scoped Matrix
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodMetric
variable {n : ℕ}
open GlobalTheory.GoodMetric.LinSubst

theorem P2M_GlobalTheory_GoodMetric_LinSubst_prod_X_eq_monomial__2b1a167fe166 {ι : Type} [Fintype ι] (f : ι → Fin n × Fin n) :
    (∏ i, X (f i) : MvPolynomial (Fin n × Fin n) ℂ) = monomial (∑ i, Finsupp.single (f i) 1) 1 := by sorry

alias «GlobalTheory».«GoodMetric».«LinSubst».«prod_X_eq_monomial'» := P2M_GlobalTheory_GoodMetric_LinSubst_prod_X_eq_monomial__2b1a167fe166
