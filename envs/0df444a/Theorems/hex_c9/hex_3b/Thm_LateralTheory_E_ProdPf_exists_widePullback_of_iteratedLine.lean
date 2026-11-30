-- Prove2me | Theorems.hex_c9.hex_3b.Thm_LateralTheory_E_ProdPf_exists_widePullback_of_iteratedLine
-- name    : LateralTheory.E.ProdPf.exists_widePullback_of_iteratedLine
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:03:11.115163+00:00
-- url     : https://prove2.me/theorems/c93b3c65-d2fb-59bd-98f6-21775b20db26
-- title:
--   Prod Pf: exists wide Pullback of iterated Line
-- statement:
--   The Prod Pf construction uses the exists wide Pullback of iterated Line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProdPf.lean#L32-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProdPf.lean#L32-L77

import Definitions.hex_a6.hex_b1.Def_Development_EtaleCohomology_EtaleSheaves_ChowGraphCut
import Definitions.hex_01.hex_7a.Def_Development_EtaleCohomology_EtaleSheaves_ProdPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.ChowLCut LateralTheory.E.ChowGraphCut
open LateralTheory LateralTheory.E LateralTheory.E.ProdPf

theorem LateralTheory.E.ProdPf.exists_widePullback_of_iteratedLine (hI : IterComp) {S : Scheme.{0}} : ∀ (n : ℕ) (Pj : Fin n → Scheme.{0}) (qj : ∀ j, Pj j ⟶ S),
    (∀ j, IterLine (qj j)) →
    ∃ (P : Scheme.{0}) (q : P ⟶ S) (π : ∀ j, P ⟶ Pj j), IterLine q ∧ (∀ j, π j ≫ qj j = q) ∧
      ∀ {T : Scheme.{0}} (t : T ⟶ S) (f : ∀ j, T ⟶ Pj j), (∀ j, f j ≫ qj j = t) →
        ∃! g : T ⟶ P, g ≫ q = t ∧ ∀ j, g ≫ π j = f j := by sorry
