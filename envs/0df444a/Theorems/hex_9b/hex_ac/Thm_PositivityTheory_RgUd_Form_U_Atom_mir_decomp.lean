-- Prove2me | Theorems.hex_9b.hex_ac.Thm_PositivityTheory_RgUd_Form_U_Atom_mir_decomp
-- name    : PositivityTheory.RgUd.Form.U.Atom.mir_decomp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:52:46.779581+00:00
-- url     : https://prove2.me/theorems/9bac54a4-9a8b-5329-a314-589d5dab09c5
-- title:
--   Atom: mir decomp
-- statement:
--   The Atom construction uses the mir decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/IsotropicAtoms/FinSumFinEquivSymmDite.lean#L157-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/IsotropicAtoms/FinSumFinEquivSymmDite.lean#L157-L169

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

theorem PositivityTheory.RgUd.Form.U.Atom.mir_decomp (m N : ℕ) (h : m + 2 ≤ N) (p : GL (Fin (m + 2)) k) (hp : p ∈ Mir k (m + 1)) :
    ∃ (x : Fin (m + 1) → k) (g : GL (Fin (m + 1)) k),
      blkAt k (m + 2) N h p = colEl k m N h x * blkAt k (m + 1) N (by omega) g ∧
      Matrix.GeneralLinearGroup.det p = Matrix.GeneralLinearGroup.det g := by sorry
