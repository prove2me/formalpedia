-- Prove2me | Theorems.hex_a9.hex_f3.Thm_GroundTheory_Automorphic_GJGlobal_inv_one_add_mul_pow_le
-- name    : GroundTheory.Automorphic.GJGlobal.inv_one_add_mul_pow_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:15:24.86741+00:00
-- url     : https://prove2.me/theorems/a9f3874b-1431-5f3f-be38-40e75232e260
-- title:
--   GJGlobal: inv one add mul pow le
-- statement:
--   The GJGlobal construction uses the inv one add mul pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLattice.lean#L464-L479
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLattice.lean#L464-L479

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
variable {n : ℕ}

theorem GroundTheory.Automorphic.GJGlobal.inv_one_add_mul_pow_le {ρ w : ℝ} (hρ : 0 < ρ) (hw : 0 ≤ w) (M : ℕ) :
    ((1 + ρ * w) ^ M)⁻¹ ≤ (max 1 ρ⁻¹) ^ M * ((1 + w) ^ M)⁻¹ := by sorry
