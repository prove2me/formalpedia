-- Prove2me | Theorems.hex_b3.hex_a7.Thm_UpperTheory_acy_middle_of_shortExact
-- name    : UpperTheory.acy_middle_of_shortExact
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:44:19.851174+00:00
-- url     : https://prove2.me/theorems/b3a7e696-c1be-503b-8430-55a834f11be2
-- title:
--   Upper Theory: acy middle of short Exact
-- statement:
--   The Upper Theory construction uses the acy middle of short Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/AcyMiddleOfShortExact.lean#L6-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/AcyMiddleOfShortExact.lean#L6-L18

import Definitions.hex_ae.hex_33.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_BconeDefs
import Definitions.hex_45.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyCoefficientLongExactSequenceStatement
import Definitions.hex_e7.hex_46.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_AcyMiddleOfShortExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Bc

theorem UpperTheory.acy_middle_of_shortExact :
    ∀ (Q : Scheme.{0} → Prop) (S : ShortComplex (Shv ℤ)), S.ShortExact → Acy Q S.X₁ → Acy Q S.X₃ → Acy Q S.X₂ := by sorry
