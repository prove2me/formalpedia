-- Prove2me | Theorems.hex_c7.hex_c5.Thm_GlobalTheory_BcEigen_rename_rootIdx_lin
-- name    : GlobalTheory.BcEigen.rename_rootIdx_lin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:43:11.293648+00:00
-- url     : https://prove2.me/theorems/c7c5d464-18c0-5664-b42d-af7f25d7513f
-- title:
--   Bc Eigen: rename root Idx lin
-- statement:
--   The Bc Eigen construction uses the rename root Idx lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelabelRootPowerSumAndSigns.lean#L51-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelabelRootPowerSumAndSigns.lean#L51-L59

import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_3b.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveV
import Definitions.hex_e2.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootIdx
import Definitions.hex_56.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelabelRootPowerSumAndSigns
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open GlobalTheory.CovTestDR
open GlobalTheory.BcEigen
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BcEigen
open GlobalTheory.FlagPoly

theorem GlobalTheory.BcEigen.rename_rootIdx_lin (ι : Type) [Fintype ι] [DecidableEq ι] (N j : ℕ) (h : j ≤ N) (f : Bool → ℝ) :
    rename (rootIdx ι N j) (∑ τ, ∑ i : Fin N, C (f (decide ((i : ℕ) < j))) * X (τ, i) : Pol ι N) =
      ∑ a, C (f a.2) * eSum (rkB ι N j) a := by sorry
