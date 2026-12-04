-- Prove2me | Theorems.hex_79.hex_2f.Thm_GroundTheory_Automorphic_GJGlobal_infNorm_le_norm_infPartPi
-- name    : GroundTheory.Automorphic.GJGlobal.infNorm_le_norm_infPartPi
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:15:07.684481+00:00
-- url     : https://prove2.me/theorems/792f5330-97bb-54f1-a76b-318292d0bcdb
-- title:
--   GJGlobal: inf Norm le norm inf Part Pi
-- statement:
--   The GJGlobal construction uses the inf Norm le norm inf Part Pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLattice.lean#L115-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLattice.lean#L115-L125

import Mathlib
import Definitions.hex_f7.hex_a7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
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
variable {K : Type*} [Field K] [NumberField K]
variable {n : ℕ}

theorem GroundTheory.Automorphic.GJGlobal.infNorm_le_norm_infPartPi (X : Matrix (Fin n) (Fin n) 𝔸[K]) :
    infNorm X ≤ (n * n * Fintype.card (InfinitePlace K) : ℝ) *
      ‖infPartPi (matrixCoordEquiv X)‖ := by sorry
