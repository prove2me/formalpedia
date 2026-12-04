-- Prove2me | Theorems.hex_d3.hex_9c.Thm_GroundTheory_Automorphic_GJGlobal_exists_majorant
-- name    : GroundTheory.Automorphic.GJGlobal.exists_majorant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:13:25.432488+00:00
-- url     : https://prove2.me/theorems/d39ccbc9-e322-55ad-98d3-353a5d1e2bf1
-- title:
--   GJGlobal: exists majorant
-- statement:
--   The GJGlobal construction uses the exists majorant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLattice.lean#L209-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLattice.lean#L209-L248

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

theorem GroundTheory.Automorphic.GJGlobal.exists_majorant {Φ : Matrix (Fin n) (Fin n) 𝔸[K] → ℂ}
    (hΦ : Φ ∈ matrixSchwartzBruhat K n) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ, ∀ X : Matrix (Fin n) (Fin n) 𝔸[K],
      ‖Φ X‖ ≤ C * ((1 + infNorm X) ^ M)⁻¹ * (if IsInBox I X then 1 else 0) := by sorry
