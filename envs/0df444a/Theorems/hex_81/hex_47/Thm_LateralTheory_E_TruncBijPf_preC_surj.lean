-- Prove2me | Theorems.hex_81.hex_47.Thm_LateralTheory_E_TruncBijPf_preC_surj
-- name    : LateralTheory.E.TruncBijPf.preC_surj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T16:03:36.214515+00:00
-- url     : https://prove2.me/theorems/8147dccf-28c3-5987-9d53-8c759735b8ea
-- title:
--   Trunc Bij Pf: pre C surj
-- statement:
--   The Trunc Bij Pf construction uses the pre C surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TruncBijPf.lean#L36-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TruncBijPf.lean#L36-L45

import Definitions.hex_b8.hex_6f.Def_Development_EtaleCohomology_EtaleSheaves_TruncPf
import Definitions.hex_a9.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_TruncBijPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.TruncBijPf
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] {K K' L : CochainComplex C ℤ}

theorem LateralTheory.E.TruncBijPf.preC_surj (g : K ⟶ K') (n : ℤ) (hg : ∀ p : ℤ, -(n + 1) ≤ p → IsIso (g.f p))
    (hL : ∀ q : ℤ, q < 0 → IsZero (L.X q)) {j : ℤ} (hj : j ≤ n + 1) (y : Cochain K L j) :
    ∃ x : Cochain K' L j, preC g x = y := by sorry
