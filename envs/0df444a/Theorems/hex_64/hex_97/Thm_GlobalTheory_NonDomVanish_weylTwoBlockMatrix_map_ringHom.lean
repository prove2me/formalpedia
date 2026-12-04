-- Prove2me | Theorems.hex_64.hex_97.Thm_GlobalTheory_NonDomVanish_weylTwoBlockMatrix_map_ringHom
-- name    : GlobalTheory.NonDomVanish.weylTwoBlockMatrix_map_ringHom
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:35:13.88331+00:00
-- url     : https://prove2.me/theorems/64973d7c-af15-5ff8-9fbf-e83ed428908e
-- title:
--   Non Dom Vanish: weyl Two Block Matrix map ring Hom
-- statement:
--   The Non Dom Vanish construction uses the weyl Two Block Matrix map ring Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowerTriangularTwoBlockMulWeylTwoBlockEqTransvec.lean#L86-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowerTriangularTwoBlockMulWeylTwoBlockEqTransvec.lean#L86-L87

import Mathlib
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerTriangularTwoBlockMulWeylTwoBlockEqTransvec
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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

theorem GlobalTheory.NonDomVanish.weylTwoBlockMatrix_map_ringHom (a b : n) (y : S) : (weylTwoBlockMatrix a b y).map g = weylTwoBlockMatrix a b (g y) := by sorry
