-- Prove2me | Theorems.hex_80.hex_70.Thm_LateralTheory_CohomologicalPurity_GysinPf_castHs_pull
-- name    : LateralTheory.CohomologicalPurity.GysinPf.castHs_pull
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:28:43.023468+00:00
-- url     : https://prove2.me/theorems/8070c8ce-c501-5a83-aa6b-f28a85715368
-- title:
--   Gysin Pf: cast Hs pull
-- statement:
--   The Gysin Pf construction uses the cast Hs pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafGysinPf.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafGysinPf.lean#L37-L39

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

theorem LateralTheory.CohomologicalPurity.GysinPf.castHs_pull {q : ℕ} {P' P : Arrow Spc} (φ : P' ⟶ P) {a b : ℤ} (i : ℤ) (h : a = b) (x : Hs q P a i) :
    Hs.pull q φ b i (castHs i h x) = castHs i h (Hs.pull q φ a i x) := by sorry
