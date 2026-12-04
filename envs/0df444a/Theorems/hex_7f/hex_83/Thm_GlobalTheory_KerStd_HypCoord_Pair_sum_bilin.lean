-- Prove2me | Theorems.hex_7f.hex_83.Thm_GlobalTheory_KerStd_HypCoord_Pair_sum_bilin
-- name    : GlobalTheory.KerStd.HypCoord.Pair.sum_bilin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:04:13.963568+00:00
-- url     : https://prove2.me/theorems/7f8318c4-f2ea-5d85-838b-6de6cc00e271
-- title:
--   Pair: sum bilin
-- statement:
--   The Pair construction uses the sum bilin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OrthonormalLocalBasisCoordinatesDual.lean#L10-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OrthonormalLocalBasisCoordinatesDual.lean#L10-L20

import Mathlib
import Definitions.hex_0f.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingHomRhoK
import Definitions.hex_05.hex_00.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OrthonormalLocalBasisCoordinatesDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd GlobalTheory.KerStd.HypCoord Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual phFF)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)
open GlobalTheory GlobalTheory.KerStd GlobalTheory.KerStd.HypCoord GlobalTheory.KerStd.HypCoord.Pair

theorem GlobalTheory.KerStd.HypCoord.Pair.sum_bilin {R : Type*} [CommRing R] {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (F : κ → R) (G : μ → R) (X : ι → κ → R) (Y : ι → μ → R) :
    ∑ i, (∑ k, F k * X i k) * (∑ m, G m * Y i m) = ∑ k, ∑ m, F k * G m * ∑ i, X i k * Y i m := by sorry
