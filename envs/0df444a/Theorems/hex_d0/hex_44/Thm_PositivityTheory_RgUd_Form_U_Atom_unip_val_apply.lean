-- Prove2me | Theorems.hex_d0.hex_44.Thm_PositivityTheory_RgUd_Form_U_Atom_unip_val_apply
-- name    : PositivityTheory.RgUd.Form.U.Atom.unip_val_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:52:28.534061+00:00
-- url     : https://prove2.me/theorems/d044307d-6573-5f7d-b76d-22a74f7de7df
-- title:
--   Atom: unip val apply
-- statement:
--   The Atom construction uses the unip val apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/IsotropicAtoms/FinSumFinEquivSymmDite.lean#L21-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/IsotropicAtoms/FinSumFinEquivSymmDite.lean#L21-L30

import Definitions.hex_e3.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_DerKer
import Definitions.hex_64.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_FinSumFinEquivSymmDite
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

theorem PositivityTheory.RgUd.Form.U.Atom.unip_val_apply (n : ℕ) (v : Multiplicative (Fin n → k)) (a b : Fin (n + 1)) :
    ((unip k n v : GL (Fin (n + 1)) k) : Matrix (Fin (n + 1)) (Fin (n + 1)) k) a b =
      (if a = b then 1 else 0) + (if ha : (a : ℕ) < n then (if (b : ℕ) = n then v.toAdd ⟨a, ha⟩ else 0) else 0) := by sorry
