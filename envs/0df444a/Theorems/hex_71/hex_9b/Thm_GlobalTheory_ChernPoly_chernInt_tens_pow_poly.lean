-- Prove2me | Theorems.hex_71.hex_9b.Thm_GlobalTheory_ChernPoly_chernInt_tens_pow_poly
-- name    : GlobalTheory.ChernPoly.chernInt_tens_pow_poly
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T21:18:21.25229+00:00
-- url     : https://prove2.me/theorems/719be1af-948c-530f-9e4d-453d138019b1
-- title:
--   Chern Poly: chern Int tens pow poly
-- statement:
--   The Chern Poly construction uses the chern Int tens pow poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolynomialChernIntegralTensPow.lean#L17-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolynomialChernIntegralTensPow.lean#L17-L55

import Mathlib
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_e8.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernIntegralOneEqMongeAmpereIntegralStatement
import Definitions.hex_e3.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolynomialMongeAmpereMassAddZsmulStatement
import Definitions.hex_24.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexPointsSmoothProjVarietyCompactManifoldStatement
import Definitions.hex_ae.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolynomialChernIntegralTensPow
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_71.hex_0b.Thm_GlobalTheory_Weight_IsConj_tens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.ProjVar
open GlobalTheory GlobalTheory.ChernPoly

theorem GlobalTheory.ChernPoly.chernInt_tens_pow_poly : ∀ (Y : Var ℂ) (L H : LB Y.X) (φ : Weight Y.str (RingHom.id ℂ) L)
    (ψ : Weight Y.str (RingHom.id ℂ) H), φ.IsCInf → ψ.IsCInf → ∃ P : Polynomial ℝ,
      P.eval 0 = Weight.chernInt φ Y.dim Set.univ (fun _ => 1) ∧ ∀ m : ℕ,
        Weight.chernInt (φ.tens (ψ.pow m)) Y.dim Set.univ (fun _ => 1) = P.eval (m : ℝ) := by sorry
