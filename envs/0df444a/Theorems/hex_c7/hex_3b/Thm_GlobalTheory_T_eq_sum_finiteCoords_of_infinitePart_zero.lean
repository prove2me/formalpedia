-- Prove2me | Theorems.hex_c7.hex_3b.Thm_GlobalTheory_T_eq_sum_finiteCoords_of_infinitePart_zero
-- name    : GlobalTheory.T.eq_sum_finiteCoords_of_infinitePart_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:13:58.589773+00:00
-- url     : https://prove2.me/theorems/c73b9900-4648-535e-a2e1-ba0308c74563
-- title:
--   T: eq sum finite Coords of infinite Part zero
-- statement:
--   The T construction uses the eq sum finite Coords of infinite Part zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqSumFiniteCoordsOfInfinitePartZeroStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqSumFiniteCoordsOfInfinitePartZeroStatement.lean#L11-L12

import Mathlib
import Definitions.hex_f6.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqSumFiniteCoordsOfInfinitePartZero
import Mathlib
import Definitions.hex_c8.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerAlong
import Definitions.hex_60.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientHeightLowerBoundShortIsotropicVector
import Definitions.hex_fd.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqSumFiniteCoordsOfInfinitePartZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition GlobalTheory.MixedTerm
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eq_sum_finiteCoords_of_infinitePart_zero : ∀ (D : D7) (z : AE D), infPart D z = 0 → z = ∑ k, pairA D.host.F 0 (GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies.finCoord D (GlobalTheory.HolDict.ShortVec.finPr D z) k) ⊗ₜ[D.host.F] Module.finBasis D.host.F D.host.E k := by sorry
