-- Prove2me | Theorems.hex_4e.hex_01.Thm_PositivityTheory_RgUd_Form_U_Atom_eventually_ge_lat
-- name    : PositivityTheory.RgUd.Form.U.Atom.eventually_ge_lat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:03:56.873836+00:00
-- url     : https://prove2.me/theorems/4e01ce53-7e9a-5130-af2b-513a20d6f8f0
-- title:
--   Atom: eventually ge lat
-- statement:
--   The Atom construction uses the eventually ge lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/IsotropicAtoms/EventuallyMemLat.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/IsotropicAtoms/EventuallyMemLat.lean#L30-L32

import Definitions.hex_1e.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_InvSmulEqOfSmulEq
import Definitions.hex_9d.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_EventuallyMemLat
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
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir Filter Topology
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Atom
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.RgUd.Form.U.Atom.eventually_ge_lat (m : ℕ) (A₁ : AddSubgroup (Fin (m + 1) → k)) (h1 : IsLat A₁) :
    ∀ᶠ A : {A : AddSubgroup (Fin (m + 1) → k) // IsLat A} in atTop, A₁ ≤ A.1 := by sorry
