-- Prove2me | Theorems.hex_66.hex_f1.Thm_P2M_ReciprocityTheory_AnForm_R_chart_eval__overlap_20bb187dee6b
-- name    : P2M_ReciprocityTheory_AnForm_R_chart_eval__overlap_20bb187dee6b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:39:21.968044+00:00
-- url     : https://prove2.me/theorems/66f17332-9759-5397-b979-376b77143d60
-- title:
--   P2 M Reciprocity Theory An Form R chart eval  overlap 20bb187dee6b: P2 M Reciprocity Theory An Form R chart eval  overlap 20bb187dee6b
-- statement:
--   The P2 M Reciprocity Theory An Form R chart eval  overlap 20bb187dee6b construction uses the P2 M Reciprocity Theory An Form R chart eval  overlap 20bb187dee6b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/WGermB.lean#L32-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/WGermB.lean#L32-L81

import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsClosedOfChartIdeal
import Definitions.hex_68.hex_22.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_WGermB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial AlgebraicGeometry CategoryTheory
noncomputable section
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {hP : IsMultiHomogIdeal P}

theorem P2M_ReciprocityTheory_AnForm_R_chart_eval__overlap_20bb187dee6b (p p' : (k : K) → ι k) (f : MvPolynomial (Σ k, ι k) ℂ) (a : K → ℕ)
    (hf : IsMultiHomog f a) :
    ∃ u : Γ(projX P hP, (chartOpen hP p).1 ⊓ (chartOpen hP p').1), IsUnit u ∧
      (projX P hP).presheaf.map (homOfLE (inf_le_right : (chartOpen hP p).1 ⊓ (chartOpen hP p').1 ≤ _)).op
          (eval₂ (constSec (toSpecC hP) (chartOpen hP p').1) (chartCoord hP p') f) =
        u * (projX P hP).presheaf.map
          (homOfLE (inf_le_left : (chartOpen hP p).1 ⊓ (chartOpen hP p').1 ≤ _)).op
          (eval₂ (constSec (toSpecC hP) (chartOpen hP p).1) (chartCoord hP p) f) := by sorry

alias «ReciprocityTheory».«AnForm».«R».«chart_eval₂_overlap» := P2M_ReciprocityTheory_AnForm_R_chart_eval__overlap_20bb187dee6b
