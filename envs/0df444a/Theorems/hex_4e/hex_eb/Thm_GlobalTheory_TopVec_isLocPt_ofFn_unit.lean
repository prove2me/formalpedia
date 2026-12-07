-- Prove2me | Theorems.hex_4e.hex_eb.Thm_GlobalTheory_TopVec_isLocPt_ofFn_unit
-- name    : GlobalTheory.TopVec.isLocPt_ofFn_unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:13:45.712122+00:00
-- url     : https://prove2.me/theorems/4eebe933-3cfe-52dd-bc8d-57b3f7b16621
-- title:
--   Top Vec: is Loc Pt of Fn unit
-- statement:
--   The Top Vec construction uses the is Loc Pt of Fn unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/LevelZeroFormEqBigCellIntegralTopDensityCompact.lean#L28-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/LevelZeroFormEqBigCellIntegralTopDensityCompact.lean#L28-L35

import Mathlib
import Definitions.hex_8e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Jets_ImportsAlt
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_61.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimE
import Definitions.hex_d9.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MeasurePreservingSnocMeasurableEquiv
import Definitions.hex_30.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TopDensityBigCellEqProdLevelWeightsMulTopFormStatement
import Definitions.hex_ed.hex_80.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelModuleFormEqIntegralOfCompactCoeffStatement
import Definitions.hex_3d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelZeroFormDiagonalBigCellImEqZeroStatement
import Definitions.hex_57.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AestronglyMeasurableTopVectorSmoothCoefficientStatement
import Definitions.hex_10.hex_47.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HsInnerSelfEqNormSq
import Definitions.hex_df.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelZeroFormEqBigCellIntegralTopDensityCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.TopVec Filter Topology MeasureTheory
open GlobalTheory GlobalTheory.TopVec

theorem GlobalTheory.TopVec.isLocPt_ofFn_unit {j : ℕ} (c : Fin j → ℂ) (hc : ∀ i, c i ≠ 0) :
    D.IsLocPt (List.ofFn fun l : Fin j => ((1 : ℕ), c l)) j := by sorry
