-- Prove2me | Theorems.hex_90.hex_01.Thm_UpperTheory_pull_cupPow_eq_cupPow_pull
-- name    : UpperTheory.pull_cupPow_eq_cupPow_pull
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T23:04:57.977151+00:00
-- url     : https://prove2.me/theorems/9001059e-238f-590a-810b-35f1b68ca2d4
-- title:
--   Upper Theory: pull cup Pow eq cup Pow pull
-- statement:
--   The Upper Theory construction uses the pull cup Pow eq cup Pow pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/PullCupPowEqCupPowPull.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/PullCupPowEqCupPowPull.lean#L15-L22

import Definitions.hex_33.hex_c3.Def_Development_AutomorphicArithmetic_BlowupCategories_SpanScale
import Definitions.hex_dc.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupHypercohomologyPullbackStatement
import Definitions.hex_de.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistUnitClassRootClassSpecStatement
import Definitions.hex_4d.hex_9d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_PullCupPowEqCupPowPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf UpperTheory.Blow

theorem UpperTheory.pull_cupPow_eq_cupPow_pull :
    ∀ (q : ℕ) [NeZero q] {X Y : Spc} (f : X ⟶ Y) (ξ : Ht q Y 2 1) (j : ℕ), Inv q Y → pull _ f _ _ (cpow q ξ j) = cpow q (pull _ f _ _ ξ) j := by sorry
