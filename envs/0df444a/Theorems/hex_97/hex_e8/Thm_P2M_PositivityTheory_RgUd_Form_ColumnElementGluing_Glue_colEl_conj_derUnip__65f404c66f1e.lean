-- Prove2me | Theorems.hex_97.hex_e8.Thm_P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_colEl_conj_derUnip__65f404c66f1e
-- name    : P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_colEl_conj_derUnip__65f404c66f1e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:49:42.56725+00:00
-- url     : https://prove2.me/theorems/97e8c564-9d81-5295-8b09-a9320301d912
-- title:
--   P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue col El conj der Unip  65f404c66f1e: P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue col El conj der Unip  65f404c66f1e
-- statement:
--   The P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue col El conj der Unip  65f404c66f1e construction uses the P2 M Positivity Theory Rg Ud Form Column Element Gluing Glue col El conj der Unip  65f404c66f1e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/TransversalSums/ContinuousBlkAtApply.lean#L351-L413
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/TransversalSums/ContinuousBlkAtApply.lean#L351-L413

import Definitions.hex_40.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_AvgData
import Definitions.hex_20.hex_4b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_TransversalSums_ContinuousBlkAtApply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.ColumnElementGluing
open PositivityTheory.RgUd.Form
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open PositivityTheory.RgUd.Form.ColumnElementGluing.Glue

theorem P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_colEl_conj_derUnip__65f404c66f1e (ψ : AddChar k Circle) {m N : ℕ} (h : m + 2 ≤ N) (x : Fin (m + 1) → k)
    (u' : derUnip k N (m + 2)) :
    ∃ hm : colEl k m N h x * (u' : GL (Fin N) k) * (colEl k m N h x)⁻¹ ∈ derUnip k N (m + 2),
      lvlChar k ψ N (m + 2) ⟨_, hm⟩ = lvlChar k ψ N (m + 2) u' := by sorry

alias «PositivityTheory».«RgUd».«Form».«ColumnElementGluing».«Glue».«colEl_conj_derUnip'» := P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_colEl_conj_derUnip__65f404c66f1e
