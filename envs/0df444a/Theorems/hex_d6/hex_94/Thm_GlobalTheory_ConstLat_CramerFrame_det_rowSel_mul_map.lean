-- Prove2me | Theorems.hex_d6.hex_94.Thm_GlobalTheory_ConstLat_CramerFrame_det_rowSel_mul_map
-- name    : GlobalTheory.ConstLat.CramerFrame.det_rowSel_mul_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:53:49.427214+00:00
-- url     : https://prove2.me/theorems/d6944968-c65b-524f-b9aa-5a0221290c4f
-- title:
--   Cramer Frame: det row Sel mul map
-- statement:
--   The Cramer Frame construction uses the det row Sel mul map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TriangularChartMinorComparison.lean#L26-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TriangularChartMinorComparison.lean#L26-L33

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_fa.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FnEquivApply
import Definitions.hex_36.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorsTriangularChangeInvariant
import Definitions.hex_45.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularMatricesValueMultiplicative
import Definitions.hex_53.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionEquivRegularUnitValue
import Definitions.hex_84.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CramerTriBlockTriangular
import Definitions.hex_19.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodReductionExtendsRegular
import Definitions.hex_8e.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularChartMinorComparison
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat GlobalTheory.WholeFlag.Glue GlobalTheory.ConstLat.CramerFrame
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstLat GlobalTheory.ConstLat.CramerFrame

theorem GlobalTheory.ConstLat.CramerFrame.det_rowSel_mul_map {R S : Type} [CommRing R] [CommRing S] (ψ : R →+* S) {g : ℕ} (τ : Fin g → Fin (g + g))
    (M : Matrix (Fin (g + g)) (Fin g) R) :
    Matrix.det ((rowSel τ : Matrix (Fin g) (Fin (g + g)) S) * M.map ψ) =
      ψ (Matrix.det ((rowSel τ : Matrix (Fin g) (Fin (g + g)) R) * M)) := by sorry
