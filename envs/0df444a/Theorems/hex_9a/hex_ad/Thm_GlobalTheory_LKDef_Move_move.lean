-- Prove2me | Theorems.hex_9a.hex_ad.Thm_GlobalTheory_LKDef_Move_move
-- name    : GlobalTheory.LKDef.Move.move
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:37:30.483198+00:00
-- url     : https://prove2.me/theorems/9aadbc15-18ae-5fb1-bbfd-de666b1bedfd
-- title:
--   Move: move
-- statement:
--   The Move construction uses the move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MarkedFieldPairsEquivDefiniteFieldPairsOdd.lean#L37-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MarkedFieldPairsEquivDefiniteFieldPairsOdd.lean#L37-L42

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagHermitianTrivialOfSumFourSquares
import Definitions.hex_91.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolynomialMoveDefiniteSimilitudePairMarkedStatement
import Definitions.hex_db.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KottwitzTermEqDefinitePairOfLocalIsometryStatement
import Definitions.hex_36.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelatedPairsOrbitalTermEqStatement
import Definitions.hex_b7.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KottwitzPairScalarIsomorphicEquivalence
import Definitions.hex_43.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MkEqIffRelAndOutRel
import Definitions.hex_f3.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelatedPairsSamePolarization
import Definitions.hex_9b.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MarkIffOfRel
import Definitions.hex_b2.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TermEqOfSimilitudeRelStatement
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MarkedFieldPairsEquivDefiniteFieldPairsOdd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKDef GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKDef GlobalTheory.LKDef.Move
variable {p : ℕ} [Fact p.Prime] {G : HTGroup p}

theorem GlobalTheory.LKDef.Move.move (y : G.Cˣ) (s : ℚ) (g b b' : G.C) (A : Polynomial G.F)
    (hb : b' = algebraMap ℚ G.C s * (y * b * sh G y)) :
    Polynomial.aeval ((y : G.C) * g * ((y⁻¹ : G.Cˣ) : G.C)) A * b' =
      algebraMap ℚ G.C s * (y * (Polynomial.aeval g A * b) * sh G y) := by sorry
