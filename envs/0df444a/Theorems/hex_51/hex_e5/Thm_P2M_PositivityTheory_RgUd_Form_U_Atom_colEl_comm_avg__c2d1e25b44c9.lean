-- Prove2me | Theorems.hex_51.hex_e5.Thm_P2M_PositivityTheory_RgUd_Form_U_Atom_colEl_comm_avg__c2d1e25b44c9
-- name    : P2M_PositivityTheory_RgUd_Form_U_Atom_colEl_comm_avg__c2d1e25b44c9
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:51:01.702228+00:00
-- url     : https://prove2.me/theorems/51e59341-20b3-5972-a54e-0d81b1c1a88a
-- title:
--   P2 M Positivity Theory Rg Ud Form U Atom col El comm avg  c2d1e25b44c9: P2 M Positivity Theory Rg Ud Form U Atom col El comm avg  c2d1e25b44c9
-- statement:
--   The P2 M Positivity Theory Rg Ud Form U Atom col El comm avg  c2d1e25b44c9 construction uses the P2 M Positivity Theory Rg Ud Form U Atom col El comm avg  c2d1e25b44c9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/IsotropicAtoms/InvSmulEqOfSmulEq.lean#L166-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/IsotropicAtoms/InvSmulEqOfSmulEq.lean#L166-L175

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

theorem P2M_PositivityTheory_RgUd_Form_U_Atom_colEl_comm_avg__c2d1e25b44c9 (hψ : Continuous ψ) (hπ : IsSmooth π) (ξ : Fin (m + 1) → k)
    {A : AddSubgroup (Fin (m + 1) → k)} (hA : IsLat A) (a : Fin (m + 1) → k) (v : V) :
    π (colEl k m N h a) (avg ψ h π ξ A v) = avg ψ h π ξ A (π (colEl k m N h a) v) := by sorry

alias «PositivityTheory».«RgUd».«Form».«U».«Atom».«colEl_comm_avg'» := P2M_PositivityTheory_RgUd_Form_U_Atom_colEl_comm_avg__c2d1e25b44c9
