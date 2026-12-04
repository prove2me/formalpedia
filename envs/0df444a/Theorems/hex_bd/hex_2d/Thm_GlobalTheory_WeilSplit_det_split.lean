-- Prove2me | Theorems.hex_bd.hex_2d.Thm_GlobalTheory_WeilSplit_det_split
-- name    : GlobalTheory.WeilSplit.det_split
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:58:05.237648+00:00
-- url     : https://prove2.me/theorems/bd2dc1ea-145a-5d3e-915d-1188b7f149b1
-- title:
--   Weil Split: det split
-- statement:
--   The Weil Split construction uses the det split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IdempotentMulCutSubOneEntry.lean#L60-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IdempotentMulCutSubOneEntry.lean#L60-L63

import Mathlib
import Definitions.hex_a7.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitSumStabLattice
import Definitions.hex_e1.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceWeilRepLatticeVacuumCharacter
import Definitions.hex_60.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepSchrodingerModelHalfSubstitution
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_48.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulCutSubOneEntry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.WeilSplit
variable {R : Type} [CommRing R]

theorem GlobalTheory.WeilSplit.det_split {e e' d d₁ d₂ : R} (h3 : e * e' = 0) (k1 : e * d₁ = e * d)
    (k2 : e' * d₂ = e' * d) : (e + e') * d + (1 - (e + e')) = (e * d₁ + (1 - e)) * (e' * d₂ + (1 - e')) := by sorry
