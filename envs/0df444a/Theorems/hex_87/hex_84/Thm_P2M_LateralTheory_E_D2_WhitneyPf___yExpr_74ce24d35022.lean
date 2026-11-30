-- Prove2me | Theorems.hex_87.hex_84.Thm_P2M_LateralTheory_E_D2_WhitneyPf___yExpr_74ce24d35022
-- name    : P2M_LateralTheory_E_D2_WhitneyPf___yExpr_74ce24d35022
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:46:15.999178+00:00
-- url     : https://prove2.me/theorems/8784a8b0-817d-5564-a63e-8ae04fdff78a
-- title:
--   P2 M Lateral Theory E D2 Whitney Pf   y Expr 74ce24d35022: P2 M Lateral Theory E D2 Whitney Pf   y Expr 74ce24d35022
-- statement:
--   The P2 M Lateral Theory E D2 Whitney Pf   y Expr 74ce24d35022 construction uses the P2 M Lateral Theory E D2 Whitney Pf   y Expr 74ce24d35022 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafWhitneyPf.lean#L87-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafWhitneyPf.lean#L87-L93

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_8c.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafWhitneyPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.D2 LateralTheory.E.D2.WhitneyPf
variable {q : ℕ}
variable [NeZero q]

theorem P2M_LateralTheory_E_D2_WhitneyPf___yExpr_74ce24d35022 (P : Collected q) {E E' : Spc} (hE : Inv q E) (hE' : Inv q E') (g : E' ⟶ E) (L : E' ⟶ ofCat (glCat 1))
    (c : ∀ j : ℕ, Ht q E (2 * j) j) (a : ℕ) :
    P.ι hE' a (yExpr g L c a) = ∑ j ∈ Finset.range (a + 1), P.map g hE' hE (P.ι hE j (c j)) * P.deg1 hE' (c1 q L) ^ (a - j) := by sorry

alias «LateralTheory».«E».«D2».«WhitneyPf».«ι_yExpr» := P2M_LateralTheory_E_D2_WhitneyPf___yExpr_74ce24d35022
