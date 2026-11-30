-- Prove2me | Theorems.hex_c4.hex_1b.Thm_GroundTheory_Automorphic_Reduction_ideleModule_det_diagUnits_posIdele
-- name    : GroundTheory.Automorphic.Reduction.ideleModule_det_diagUnits_posIdele
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:05:29.150003+00:00
-- url     : https://prove2.me/theorems/c41ba790-427c-5343-9ac5-0d6b9ceb4e11
-- title:
--   Reduction: idele Module det diag Units pos Idele
-- statement:
--   The Reduction construction uses the idele Module det diag Units pos Idele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Reduction.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Reduction.lean#L36-L41

import Mathlib
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_39.hex_12.Def_GroundTheory_AutomorphicForms_ReductionSplitting
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_0d.hex_82.Def_GroundTheory_AutomorphicForms_ReductionLocalVolume
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open MeasureTheory
open scoped Pointwise ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.Reduction.ideleModule_det_diagUnits_posIdele (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) :
    (ideleModule K (AdelicGLn.det K n (diagUnits n fun i => posIdele (K := K) (r i) (hr i))) : ℝ) =
      (∏ i, r i) ^ Module.finrank ℚ K := by sorry
