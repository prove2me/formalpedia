-- Prove2me | Theorems.hex_4f.hex_c1.Thm_GroundTheory_Automorphic_Reduction_mul_centralSection_mem_siegelSet
-- name    : GroundTheory.Automorphic.Reduction.mul_centralSection_mem_siegelSet
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:06:20.30382+00:00
-- url     : https://prove2.me/theorems/4fc1c79e-8c66-577a-aac3-699d06cd63e9
-- title:
--   Reduction: mul central Section mem siegel Set
-- statement:
--   The Reduction construction uses the mul central Section mem siegel Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Reduction.lean#L107-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Reduction.lean#L107-L121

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

theorem GroundTheory.Automorphic.Reduction.mul_centralSection_mem_siegelSet {ω : Set (AdelicGLn.AdelicGL K n)} {t : ℝ}
    {g : AdelicGLn.AdelicGL K n} (hg : g ∈ siegelSet n ω t) (s : {r : ℝ // 0 < r}) :
    g * centralSection K n s ∈ siegelSet n ω t := by sorry
