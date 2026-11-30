-- Prove2me | Theorems.hex_c3.hex_7a.Thm_LateralTheory_CohomologicalPurity_GysinPf_castHs_val
-- name    : LateralTheory.CohomologicalPurity.GysinPf.castHs_val
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:28:41.425077+00:00
-- url     : https://prove2.me/theorems/c37a0092-0005-5247-afb7-7c69495fecc3
-- title:
--   Gysin Pf: cast Hs val
-- statement:
--   The Gysin Pf construction uses the cast Hs val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafGysinPf.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafGysinPf.lean#L41-L43

import Definitions.hex_fb.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExc
import Definitions.hex_d7.hex_86.Def_Development_EtaleCohomology_CohomologicalPurity_LeafGysinPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity
open LateralTheory.CohomologicalPurity.GysinPf

theorem LateralTheory.CohomologicalPurity.GysinPf.castHs_val {Q q : ℕ} {P : Arrow Spc} {a b : ℤ} (i : ℤ) (h : a = b) (x : Hs Q P a i) (y : Hs q P a i)
    (hxy : y.1 = red Q q _ a i x.1) : (castHs i h y).1 = red Q q _ b i (castHs i h x).1 := by sorry
