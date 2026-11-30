-- Prove2me | Theorems.hex_9d.hex_99.Thm_P2M_PositivityTheory_RgUd_Form_U_Atom_avg_sum__9bd56d7590c5
-- name    : P2M_PositivityTheory_RgUd_Form_U_Atom_avg_sum__9bd56d7590c5
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:51:58.583043+00:00
-- url     : https://prove2.me/theorems/9d997164-0142-5805-8064-b0ec56dcbc71
-- title:
--   P2 M Positivity Theory Rg Ud Form U Atom avg sum  9bd56d7590c5: P2 M Positivity Theory Rg Ud Form U Atom avg sum  9bd56d7590c5
-- statement:
--   The P2 M Positivity Theory Rg Ud Form U Atom avg sum  9bd56d7590c5 construction uses the P2 M Positivity Theory Rg Ud Form U Atom avg sum  9bd56d7590c5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/IsotropicAtoms/InvSmulEqOfSmulEq.lean#L257-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/IsotropicAtoms/InvSmulEqOfSmulEq.lean#L257-L264

import Definitions.hex_64.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_FinSumFinEquivSymmDite
import Definitions.hex_6a.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_ChartRestriction
import Definitions.hex_1e.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_InvSmulEqOfSmulEq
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
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Atom
open PositivityTheory.RgUd.Form
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {m N : ℕ} (h : m + 2 ≤ N) {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V)
  (ψ : AddChar k Circle)

theorem P2M_PositivityTheory_RgUd_Form_U_Atom_avg_sum__9bd56d7590c5 (hψ : Continuous ψ) (hπ : IsSmooth π) (ξ : Fin (m + 1) → k) {A : AddSubgroup (Fin (m + 1) → k)}
    (hA : IsLat A) {ι : Type} (s : Finset ι) (f : ι → V) :
    avg ψ h π ξ A (∑ i ∈ s, f i) = ∑ i ∈ s, avg ψ h π ξ A (f i) := by sorry

alias «PositivityTheory».«RgUd».«Form».«U».«Atom».«avg_sum'» := P2M_PositivityTheory_RgUd_Form_U_Atom_avg_sum__9bd56d7590c5
