-- Prove2me | Theorems.hex_6a.hex_46.Thm_LateralTheory_E_t_D3Cut_lift_fst
-- name    : LateralTheory.E.t_D3Cut.lift_fst
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:47:45.204221+00:00
-- url     : https://prove2.me/theorems/6a467350-351a-5ace-adf0-e14f8fd4e2cf
-- title:
--   t D3 Cut: lift fst
-- statement:
--   The t D3 Cut construction uses the lift fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ValSuccAbove.lean#L138-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ValSuccAbove.lean#L138-L147

import Definitions.hex_03.hex_f5.Def_Development_EtaleCohomology_EtaleSheaves_EtaleGroupHomologySlantOfDeltaCochain
import Definitions.hex_71.hex_a2.Def_Development_EtaleCohomology_EtaleSheaves_ValSuccAbove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.t_D3Cut

theorem LateralTheory.E.t_D3Cut.lift_fst {P Q : Spc} {n : SimplexCategoryᵒᵖ} {W : PSh} (u : W ⟶ P.obj n) (v : W ⟶ Q.obj n) :
    haveI := ev_pres P Q n
    (prod.lift u v ≫ (PreservesLimitPair.iso ((evaluation SimplexCategoryᵒᵖ PSh).obj n) P Q).inv) ≫
      (prod.fst : P ⨯ Q ⟶ P).app n = u ∧
    (prod.lift u v ≫ (PreservesLimitPair.iso ((evaluation SimplexCategoryᵒᵖ PSh).obj n) P Q).inv) ≫
      (prod.snd : P ⨯ Q ⟶ Q).app n = v := by sorry
