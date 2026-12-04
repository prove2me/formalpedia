-- Prove2me | Theorems.hex_be.hex_76.Thm_GlobalTheory_NonDomVanish_lowerTriangularTwoBlockMatrix_diag_apply
-- name    : GlobalTheory.NonDomVanish.lowerTriangularTwoBlockMatrix_diag_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:35:10.618514+00:00
-- url     : https://prove2.me/theorems/be762623-a4f0-5df1-9061-e6d0dd713be3
-- title:
--   Non Dom Vanish: lower Triangular Two Block Matrix diag apply
-- statement:
--   The Non Dom Vanish construction uses the lower Triangular Two Block Matrix diag apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowerTriangularTwoBlockMulWeylTwoBlockEqTransvec.lean#L91-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowerTriangularTwoBlockMulWeylTwoBlockEqTransvec.lean#L91-L98

import Mathlib
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerTriangularTwoBlockMulWeylTwoBlockEqTransvec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.FrameEval
open GlobalTheory GlobalTheory.NonDomVanish
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
open Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {S : Type} [CommRing S]
variable {S' : Type} [CommRing S'] (g : S →+* S')

theorem GlobalTheory.NonDomVanish.lowerTriangularTwoBlockMatrix_diag_apply {n : Type} [Fintype n] [DecidableEq n] {S : Type} [CommRing S] (a b : n) (hab : a ≠ b)
    (s y : S) (i : n) : lowerTriangularTwoBlockMatrix a b s y i i = if i = a then s else if i = b then y else 1 := by sorry
