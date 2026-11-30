-- Prove2me | Theorems.hex_ac.hex_80.Thm_P2M_PositivityTheory_RgUd_Form_U_Atom_glEmb_mem_Mir__c56aae50e2b1
-- name    : P2M_PositivityTheory_RgUd_Form_U_Atom_glEmb_mem_Mir__c56aae50e2b1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:53:38.465058+00:00
-- url     : https://prove2.me/theorems/ac8091a4-5046-5291-9dc0-f68ea68ed5f0
-- title:
--   P2 M Positivity Theory Rg Ud Form U Atom gl Emb mem Mir  c56aae50e2b1: P2 M Positivity Theory Rg Ud Form U Atom gl Emb mem Mir  c56aae50e2b1
-- statement:
--   The P2 M Positivity Theory Rg Ud Form U Atom gl Emb mem Mir  c56aae50e2b1 construction uses the P2 M Positivity Theory Rg Ud Form U Atom gl Emb mem Mir  c56aae50e2b1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/IsotropicAtoms/FinSumFinEquivSymmDite.lean#L155-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/IsotropicAtoms/FinSumFinEquivSymmDite.lean#L155-L155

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

theorem P2M_PositivityTheory_RgUd_Form_U_Atom_glEmb_mem_Mir__c56aae50e2b1 (m : ℕ) (g : GL (Fin (m + 1)) k) : glEmb k (m + 1) g ∈ Mir k (m + 1) := by sorry

alias «PositivityTheory».«RgUd».«Form».«U».«Atom».«glEmb_mem_Mir'» := P2M_PositivityTheory_RgUd_Form_U_Atom_glEmb_mem_Mir__c56aae50e2b1
