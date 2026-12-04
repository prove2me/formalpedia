-- Prove2me | Theorems.hex_66.hex_cd.Thm_GroundTheory_Automorphic_GJGlobal_exists_le_infNorm_of_isInBox
-- name    : GroundTheory.Automorphic.GJGlobal.exists_le_infNorm_of_isInBox
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:15:03.449775+00:00
-- url     : https://prove2.me/theorems/66cdf5d2-2be4-5d32-9678-e436f6d9c06d
-- title:
--   GJGlobal: exists le inf Norm of is In Box
-- statement:
--   The GJGlobal construction uses the exists le inf Norm of is In Box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLattice.lean#L538-L623
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLattice.lean#L538-L623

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

theorem GroundTheory.Automorphic.GJGlobal.exists_le_infNorm_of_isInBox (hn : 0 < n) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ W : AdelicGLn.AdelicGL K n, (Reduction.detModule K n W : ℝ) = 1 →
      IsInBox I (W : Matrix (Fin n) (Fin n) 𝔸[K]) →
        c₀ ≤ infNorm (W : Matrix (Fin n) (Fin n) 𝔸[K]) := by sorry
