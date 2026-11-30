-- Prove2me | Theorems.hex_4f.hex_f6.Thm_P2M_ReciprocityTheory_AnForm_R_val_eval__b1e378296c3f
-- name    : P2M_ReciprocityTheory_AnForm_R_val_eval__b1e378296c3f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T07:39:50.611861+00:00
-- url     : https://prove2.me/theorems/4ff66770-e2bd-5125-ae0b-e152f477f27c
-- title:
--   P2 M Reciprocity Theory An Form R val eval  b1e378296c3f: P2 M Reciprocity Theory An Form R val eval  b1e378296c3f
-- statement:
--   The P2 M Reciprocity Theory An Form R val eval  b1e378296c3f construction uses the P2 M Reciprocity Theory An Form R val eval  b1e378296c3f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/SecHomSurjective.lean#L12-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/SecHomSurjective.lean#L12-L26

import Definitions.hex_6e.hex_2a.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_StalkLoc
import Definitions.hex_51.hex_95.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FromSpecResidueFieldAppTopIso
import Definitions.hex_0c.hex_7d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_SecHomSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open AlgebraicGeometry CategoryTheory MvPolynomial
noncomputable section
variable {W : Scheme.{0}} {sW : W ⟶ Spec (.of ℂ)}

theorem P2M_ReciprocityTheory_AnForm_R_val_eval__b1e378296c3f {S : Scheme.{0}} (s : S ⟶ Spec (.of ℂ)) [LocallyOfFiniteType s] {U : S.Opens}
    {σ : Type} (u : σ → Γ(S, U)) (F : MvPolynomial σ ℂ) (x : S) (hx : x ∈ U)
    (hc : IsClosed ({x} : Set S)) :
    val s (eval₂ (constSec s U) u F) x hx = eval (fun t => val s (u t) x hx) F := by sorry

alias «ReciprocityTheory».«AnForm».«R».«val_eval₂» := P2M_ReciprocityTheory_AnForm_R_val_eval__b1e378296c3f
