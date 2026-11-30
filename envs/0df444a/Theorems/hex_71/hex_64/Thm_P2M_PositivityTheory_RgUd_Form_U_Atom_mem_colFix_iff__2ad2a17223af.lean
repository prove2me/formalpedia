-- Prove2me | Theorems.hex_71.hex_64.Thm_P2M_PositivityTheory_RgUd_Form_U_Atom_mem_colFix_iff__2ad2a17223af
-- name    : P2M_PositivityTheory_RgUd_Form_U_Atom_mem_colFix_iff__2ad2a17223af
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:52:30.354372+00:00
-- url     : https://prove2.me/theorems/7164d534-eb10-5419-a2ed-426a8555a8de
-- title:
--   P2 M Positivity Theory Rg Ud Form U Atom mem col Fix iff  2ad2a17223af: P2 M Positivity Theory Rg Ud Form U Atom mem col Fix iff  2ad2a17223af
-- statement:
--   The P2 M Positivity Theory Rg Ud Form U Atom mem col Fix iff  2ad2a17223af construction uses the P2 M Positivity Theory Rg Ud Form U Atom mem col Fix iff  2ad2a17223af property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/IsotropicAtoms/FinSumFinEquivSymmDite.lean#L59-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/IsotropicAtoms/FinSumFinEquivSymmDite.lean#L59-L67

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

theorem P2M_PositivityTheory_RgUd_Form_U_Atom_mem_colFix_iff__2ad2a17223af (N n : ℕ) (g : GL (Fin N) k) :
    g ∈ colFix k N n ↔ ∀ i j : Fin N, (j : ℕ) < n → (g : Matrix (Fin N) (Fin N) k) i j = if i = j then 1 else 0 := by sorry

alias «PositivityTheory».«RgUd».«Form».«U».«Atom».«mem_colFix_iff'» := P2M_PositivityTheory_RgUd_Form_U_Atom_mem_colFix_iff__2ad2a17223af
