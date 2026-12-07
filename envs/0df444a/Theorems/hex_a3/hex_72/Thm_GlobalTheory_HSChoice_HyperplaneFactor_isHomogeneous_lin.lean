-- Prove2me | Theorems.hex_a3.hex_72.Thm_GlobalTheory_HSChoice_HyperplaneFactor_isHomogeneous_lin
-- name    : GlobalTheory.HSChoice.HyperplaneFactor.isHomogeneous_lin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T18:55:22.530675+00:00
-- url     : https://prove2.me/theorems/a372f377-ffdb-5a9c-99b2-e51864f2275d
-- title:
--   Hyperplane Factor: is Homogeneous lin
-- statement:
--   The Hyperplane Factor construction uses the is Homogeneous lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDvdPowOfZeros.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDvdPowOfZeros.lean#L27-L28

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

theorem GlobalTheory.HSChoice.HyperplaneFactor.isHomogeneous_lin {K : Type} [Field K] {N : ℕ} (y : Fin N → K) : (lin y).IsHomogeneous 1 := by sorry
