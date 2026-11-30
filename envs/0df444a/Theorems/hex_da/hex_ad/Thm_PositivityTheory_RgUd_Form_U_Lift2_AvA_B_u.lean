-- Prove2me | Theorems.hex_da.hex_ad.Thm_PositivityTheory_RgUd_Form_U_Lift2_AvA_B_u
-- name    : PositivityTheory.RgUd.Form.U.Lift2.AvA.B_u
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:17:23.662245+00:00
-- url     : https://prove2.me/theorems/daad2bf9-3418-5642-8d68-ebbf30340654
-- title:
--   Av A: B u
-- statement:
--   The Av A construction uses the B u property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/LatticeIndexLifts/BesselAbs.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/LatticeIndexLifts/BesselAbs.lean#L14-L17

import Definitions.hex_f9.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_LatticeIndexLifts_SummandInv
import Definitions.hex_59.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_LatticeIndexLifts_BesselAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Lift2 PositivityTheory.RgUd.Form.U.Lift2.AvA
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}

theorem PositivityTheory.RgUd.Form.U.Lift2.AvA.B_u (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (c : (Fin n → k) → ℂ) (col : (Fin n → k) → V →ₗ[ℂ] V)
    (T : Finset (Fin n → k)) (v w : V) :
    B (∑ t ∈ T, c t • col t v) w = ∑ t ∈ T, c t * B (col t v) w := by sorry
