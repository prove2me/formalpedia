-- Prove2me | Theorems.hex_98.hex_27.Thm_UpperTheory_acy_right_of_shortExact
-- name    : UpperTheory.acy_right_of_shortExact
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:44:52.5357+00:00
-- url     : https://prove2.me/theorems/98278001-b7da-5a9c-ba31-ff41b4a3a284
-- title:
--   Upper Theory: acy right of short Exact
-- statement:
--   The Upper Theory construction uses the acy right of short Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/AcyRightOfShortExact.lean#L6-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/AcyRightOfShortExact.lean#L6-L18

import Definitions.hex_ae.hex_33.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_BconeDefs
import Definitions.hex_45.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyCoefficientLongExactSequenceStatement
import Definitions.hex_a3.hex_2f.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_AcyRightOfShortExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Bc

theorem UpperTheory.acy_right_of_shortExact :
    ∀ (Q : Scheme.{0} → Prop) (S : ShortComplex (Shv ℤ)), S.ShortExact → Acy Q S.X₁ → Acy Q S.X₂ → Acy Q S.X₃ := by sorry
