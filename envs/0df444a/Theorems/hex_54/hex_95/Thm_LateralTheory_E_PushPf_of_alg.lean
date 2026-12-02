-- Prove2me | Theorems.hex_54.hex_95.Thm_LateralTheory_E_PushPf_of_alg
-- name    : LateralTheory.E.PushPf.of_alg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T15:40:51.042143+00:00
-- url     : https://prove2.me/theorems/54952ec5-609c-50be-8556-a60d1dc824f6
-- title:
--   Push Pf: of alg
-- statement:
--   The Push Pf construction uses the of alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PushPf.lean#L31-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PushPf.lean#L31-L47

import Definitions.hex_8c.hex_73.Def_Development_EtaleCohomology_EtaleSheaves_AlgResPropsPf
import Definitions.hex_f7.hex_24.Def_Development_EtaleCohomology_EtaleSheaves_PushPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.PushPf
open LateralTheory.E.t_E3Cut
variable {C D : Type} [CommRing C] [CommRing D] (v : C →+* D) (Q : Ideal D) [Q.IsPrime]

theorem LateralTheory.E.PushPf.of_alg (x : D) (h : IsAlgebraic (phi v Q).range (Ideal.Quotient.mk Q x)) :
    ∃ p : C[X], (∃ n, v (p.coeff n) ∉ Q) ∧ p.eval₂ v x ∈ Q := by sorry
