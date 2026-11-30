-- Prove2me | Theorems.hex_52.hex_ef.Thm_P2M_PositivityTheory_RgUd_Form_U_Atom_eq_unip_glEmb__741e06a7df5a
-- name    : P2M_PositivityTheory_RgUd_Form_U_Atom_eq_unip_glEmb__741e06a7df5a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:53:29.52638+00:00
-- url     : https://prove2.me/theorems/52efae8a-0fea-5925-925f-d4410c63bc8f
-- title:
--   P2 M Positivity Theory Rg Ud Form U Atom eq unip gl Emb  741e06a7df5a: P2 M Positivity Theory Rg Ud Form U Atom eq unip gl Emb  741e06a7df5a
-- statement:
--   The P2 M Positivity Theory Rg Ud Form U Atom eq unip gl Emb  741e06a7df5a construction uses the P2 M Positivity Theory Rg Ud Form U Atom eq unip gl Emb  741e06a7df5a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/IsotropicAtoms/FinSumFinEquivSymmDite.lean#L40-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/IsotropicAtoms/FinSumFinEquivSymmDite.lean#L40-L57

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

theorem P2M_PositivityTheory_RgUd_Form_U_Atom_eq_unip_glEmb__741e06a7df5a {n : ℕ} (p : Mir k n) :
    (p : GL (Fin (n + 1)) k) =
      unip k n (Multiplicative.ofAdd fun r => ((p : GL (Fin (n + 1)) k) : Matrix _ _ k) (Fin.castSucc r) (Fin.last n)) *
        glEmb k n (mirabolicProjection k n p) := by sorry

alias «PositivityTheory».«RgUd».«Form».«U».«Atom».«eq_unip_glEmb'» := P2M_PositivityTheory_RgUd_Form_U_Atom_eq_unip_glEmb__741e06a7df5a
