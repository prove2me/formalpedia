-- Prove2me | Theorems.hex_9d.hex_43.Thm_GroundTheory_Automorphic_GJGlobal_max_one_centralScale_inv_pow
-- name    : GroundTheory.Automorphic.GJGlobal.max_one_centralScale_inv_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:18:48.748276+00:00
-- url     : https://prove2.me/theorems/9d4324b7-0789-51b4-82cb-029ef7b80fc1
-- title:
--   GJGlobal: max one central Scale inv pow
-- statement:
--   The GJGlobal construction uses the max one central Scale inv pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLatticeBounds.lean#L225-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLatticeBounds.lean#L225-L238

import Mathlib
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
import Definitions.hex_5a.hex_3a.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.GJGlobal.max_one_centralScale_inv_pow (t : {r : ℝ // 0 < r}) (M : ℕ) :
    (max 1 (centralScale (K := K) n t)⁻¹) ^ M =
      (max 1 (t : ℝ)⁻¹) ^ ((M : ℝ) * ((n * Module.finrank ℚ K : ℝ))⁻¹) := by sorry
