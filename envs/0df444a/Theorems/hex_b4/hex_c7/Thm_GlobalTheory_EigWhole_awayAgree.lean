-- Prove2me | Theorems.hex_b4.hex_c7.Thm_GlobalTheory_EigWhole_awayAgree
-- name    : GlobalTheory.EigWhole.awayAgree
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:33:30.120485+00:00
-- url     : https://prove2.me/theorems/b4c7b13b-ce0b-5dd9-a9fc-e96a07167986
-- title:
--   Eig Whole: away Agree
-- statement:
--   The Eig Whole construction uses the away Agree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenAwayAgree.lean#L99-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenAwayAgree.lean#L99-L101

import Mathlib
import Definitions.hex_0e.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayAgree
import Definitions.hex_13.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LnStepInlEqInr
import Definitions.hex_ba.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenAwayAgree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField MvPolynomial CategoryTheory AlgebraicGeometry Formalism.BasicNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.EigWhole

theorem GlobalTheory.EigWhole.awayAgree : ∀ (D : D7) (O : Setup D), O.Core → ∀ (T : Finset ℕ) (R : ℝ) (c : O.s.Comp),
    GlobalTheory.EigWhole.AwayAgree O T R c := by sorry
