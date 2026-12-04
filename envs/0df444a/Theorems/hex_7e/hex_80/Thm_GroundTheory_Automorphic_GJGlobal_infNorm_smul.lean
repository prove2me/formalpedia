-- Prove2me | Theorems.hex_7e.hex_80.Thm_GroundTheory_Automorphic_GJGlobal_infNorm_smul
-- name    : GroundTheory.Automorphic.GJGlobal.infNorm_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:13:47.954483+00:00
-- url     : https://prove2.me/theorems/7e803b5e-c443-54f9-a81e-eebe2f1d586f
-- title:
--   GJGlobal: inf Norm smul
-- statement:
--   The GJGlobal construction uses the inf Norm smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLattice.lean#L105-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLattice.lean#L105-L113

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

theorem GroundTheory.Automorphic.GJGlobal.infNorm_smul {a : 𝔸[K]} {ρ : ℝ} (ha : ∀ w, ‖a.1 w‖ = ρ) (X : Matrix (Fin n) (Fin n) 𝔸[K]) :
    infNorm (a • X) = ρ * infNorm X := by sorry
