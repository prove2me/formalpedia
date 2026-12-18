-- Prove2me | Theorems.hex_54.hex_4a.Thm_GlobalTheory_GenModel_exists_normal_model
-- name    : GlobalTheory.GenModel.exists_normal_model
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T06:34:18.105914+00:00
-- url     : https://prove2.me/theorems/544a3c83-5e9a-51e4-8b7b-5ddfc6ad0578
-- title:
--   Gen Model: exists normal model
-- statement:
--   The Gen Model construction uses the exists normal model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalModelForRootMetrics.lean#L53-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalModelForRootMetrics.lean#L53-L71

import Mathlib
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_d0.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmEx
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelPresentingDivisorStatement
import Definitions.hex_46.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FamilyMetricsSmoothStatement
import Definitions.hex_ef.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricConjugationSymmetryStatement
import Definitions.hex_3a.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPullbackStatement
import Definitions.hex_24.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPowStatement
import Definitions.hex_36.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricConjugationInvariant
import Definitions.hex_c4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonRefinementModels
import Definitions.hex_c4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimLeOfIsAlgebraic
import Definitions.hex_73.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelForRootMetrics
import Theorems.hex_62.hex_12.Thm_GlobalTheory_ModelOver_exists_normal_model
import Theorems.hex_dd.hex_6d.Thm_GlobalTheory_ProjBlowup_exists_normal_model
import Theorems.hex_30.hex_34.Thm_GlobalTheory_ZH_AbelianPart_ab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Toroidal
open GlobalTheory GlobalTheory.GenModel

theorem GlobalTheory.GenModel.exists_normal_model : ∀ (D : D7) (O : Setup D), O.Core → ∀ (B : ℝ), 2 ≤ B → ∀ c : O.s.Comp, ∃ (M : TrueGeo.Model (O.var c)) (hM : ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme M.X) (L : Option (DV.Rt D.what₂.Tau O.N) → HermLB M.p) (m : ℕ+), ∀ o : Option (DV.Rt D.what₂.Tau O.N), (o.elim (O.met.ab c) (O.root0 c (FlagAr.setB O.Y B))).Induced M (L o) m 0 := by sorry
