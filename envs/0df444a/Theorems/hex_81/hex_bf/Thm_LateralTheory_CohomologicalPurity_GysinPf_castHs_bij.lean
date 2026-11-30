-- Prove2me | Theorems.hex_81.hex_bf.Thm_LateralTheory_CohomologicalPurity_GysinPf_castHs_bij
-- name    : LateralTheory.CohomologicalPurity.GysinPf.castHs_bij
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:28:43.539132+00:00
-- url     : https://prove2.me/theorems/81bfd7dd-de90-5b10-b434-75d64779c516
-- title:
--   Gysin Pf: cast Hs bij
-- statement:
--   The Gysin Pf construction uses the cast Hs bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafGysinPf.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafGysinPf.lean#L33-L35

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

theorem LateralTheory.CohomologicalPurity.GysinPf.castHs_bij {q : ℕ} {P : Arrow Spc} {a b : ℤ} (i : ℤ) (h : a = b) :
    Function.Bijective (castHs (q := q) (P := P) i h) := by sorry
