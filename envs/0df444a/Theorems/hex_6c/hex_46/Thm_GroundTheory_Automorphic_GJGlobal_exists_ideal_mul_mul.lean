-- Prove2me | Theorems.hex_6c.hex_46.Thm_GroundTheory_Automorphic_GJGlobal_exists_ideal_mul_mul
-- name    : GroundTheory.Automorphic.GJGlobal.exists_ideal_mul_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:13:25.367829+00:00
-- url     : https://prove2.me/theorems/6c466292-6381-511d-ba5b-85948ee9c52d
-- title:
--   GJGlobal: exists ideal mul mul
-- statement:
--   The GJGlobal construction uses the exists ideal mul mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLattice.lean#L262-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLattice.lean#L262-L283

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

theorem GroundTheory.Automorphic.GJGlobal.exists_ideal_mul_mul {Q : Set (Matrix (Fin n) (Fin n) 𝔸ᶠ[K])} (hQ : IsCompact Q)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : ∃ J : (FractionalIdeal (𝓞 K)⁰ K)ˣ,
      ∀ a ∈ Q, ∀ b ∈ Q, ∀ X : Matrix (Fin n) (Fin n) 𝔸ᶠ[K],
        (∀ i j, X i j ∈ idealFiniteAdeles I) → ∀ i j, (a * X * b) i j ∈ idealFiniteAdeles J := by sorry
