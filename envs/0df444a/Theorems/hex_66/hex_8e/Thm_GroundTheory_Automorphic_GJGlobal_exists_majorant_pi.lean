-- Prove2me | Theorems.hex_66.hex_8e.Thm_GroundTheory_Automorphic_GJGlobal_exists_majorant_pi
-- name    : GroundTheory.Automorphic.GJGlobal.exists_majorant_pi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:13:51.407659+00:00
-- url     : https://prove2.me/theorems/668eac9a-d402-5b48-955a-bdd3eb9c810f
-- title:
--   GJGlobal: exists majorant pi
-- statement:
--   The GJGlobal construction uses the exists majorant pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLattice.lean#L149-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLattice.lean#L149-L200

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
variable {ι : Type*} [Fintype ι]

theorem GroundTheory.Automorphic.GJGlobal.exists_majorant_pi {F : (ι → 𝔸[K]) → ℂ} (hF : F ∈ schwartzBruhatPi K ι) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ L : Set (ι → 𝔸ᶠ[K]), IsCompact L ∧ ∀ x,
      ‖F x‖ ≤ C * ((1 + ‖infPartPi x‖) ^ M)⁻¹ * L.indicator (fun _ => (1 : ℝ)) (finPartPi x) := by sorry
