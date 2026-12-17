-- Prove2me | Theorems.hex_bf.hex_33.Thm_GlobalTheory_BcEigen_rootIdx_fst_snd
-- name    : GlobalTheory.BcEigen.rootIdx_fst_snd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:43:08.454324+00:00
-- url     : https://prove2.me/theorems/bf332872-2f9d-575b-9f69-d9b19e40c821
-- title:
--   Bc Eigen: root Idx fst snd
-- statement:
--   The Bc Eigen construction uses the root Idx fst snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelabelRootPowerSumAndSigns.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelabelRootPowerSumAndSigns.lean#L42-L44

import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_3b.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveV
import Definitions.hex_e2.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootIdx
import Definitions.hex_56.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelabelRootPowerSumAndSigns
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

theorem GlobalTheory.BcEigen.rootIdx_fst_snd (ι : Type) (N j : ℕ) (x : ι × Fin N) :
    (rootIdx ι N j x).1.2 = decide ((x.2 : ℕ) < j) := by sorry
