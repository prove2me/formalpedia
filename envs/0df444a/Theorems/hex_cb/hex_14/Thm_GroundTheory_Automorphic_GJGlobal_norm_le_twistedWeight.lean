-- Prove2me | Theorems.hex_cb.hex_14.Thm_GroundTheory_Automorphic_GJGlobal_norm_le_twistedWeight
-- name    : GroundTheory.Automorphic.GJGlobal.norm_le_twistedWeight
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:13:25.483917+00:00
-- url     : https://prove2.me/theorems/cb1455f3-41dc-518a-933b-d9905d8a5791
-- title:
--   GJGlobal: norm le twisted Weight
-- statement:
--   The GJGlobal construction uses the norm le twisted Weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLattice.lean#L492-L516
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLattice.lean#L492-L516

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

theorem GroundTheory.Automorphic.GJGlobal.norm_le_twistedWeight {Φ : Matrix (Fin n) (Fin n) 𝔸[K] → ℂ} {C : ℝ} (hC : 0 ≤ C)
    {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ} {M : ℕ}
    (hmaj : ∀ X, ‖Φ X‖ ≤ C * ((1 + infNorm X) ^ M)⁻¹ * (if IsInBox I X then 1 else 0))
    (t : {r : ℝ // 0 < r}) (x y : AdelicGLn.AdelicGL K n) (ξ : Matrix (Fin n) (Fin n) K) :
    ‖Φ (((Reduction.centralSection K n t * x⁻¹ : AdelicGLn.AdelicGL K n) :
        Matrix (Fin n) (Fin n) 𝔸[K]) * ratMat ξ * (y : Matrix (Fin n) (Fin n) 𝔸[K]))‖ ≤
      C * (max 1 (centralScale (K := K) n t)⁻¹) ^ M * twistedWeight I M x y ξ := by sorry
