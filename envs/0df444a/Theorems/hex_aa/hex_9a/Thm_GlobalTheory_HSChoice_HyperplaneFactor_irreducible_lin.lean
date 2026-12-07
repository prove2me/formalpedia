-- Prove2me | Theorems.hex_aa.hex_9a.Thm_GlobalTheory_HSChoice_HyperplaneFactor_irreducible_lin
-- name    : GlobalTheory.HSChoice.HyperplaneFactor.irreducible_lin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T18:54:50.892829+00:00
-- url     : https://prove2.me/theorems/aa9a849e-8a38-5179-b5f9-a970411c1096
-- title:
--   Hyperplane Factor: irreducible lin
-- statement:
--   The Hyperplane Factor construction uses the irreducible lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDvdPowOfZeros.lean#L30-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDvdPowOfZeros.lean#L30-L39

import Mathlib
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JoinCastSucc
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_61.hex_29.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FramedLatticeZeroCycleHeight
import Definitions.hex_cb.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvdPowOfZeros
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
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HSCore GlobalTheory.HSChoice
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.HSChoice GlobalTheory.HSChoice.HyperplaneFactor

theorem GlobalTheory.HSChoice.HyperplaneFactor.irreducible_lin {K : Type} [Field K] {N : ℕ} {y : Fin N → K} (hy : y ≠ 0) : Irreducible (lin y) := by sorry
