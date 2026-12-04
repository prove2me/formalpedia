-- Prove2me | Theorems.hex_b3.hex_a1.Thm_GlobalTheory_PlaceTensor_AdjCoord_rdA_conjProj
-- name    : GlobalTheory.PlaceTensor.AdjCoord.rdA_conjProj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:57:08.265413+00:00
-- url     : https://prove2.me/theorems/b3a18a30-a878-54ae-95b4-b6df0ecfd700
-- title:
--   Adj Coord: rd A conj Proj
-- statement:
--   The Adj Coord construction uses the rd A conj Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SplitPlaceAdjointMatrixIsCoordinateEquivariant.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SplitPlaceAdjointMatrixIsCoordinateEquivariant.lean#L21-L27

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_f8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceMatrixCoordinateOnHalfStatement
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinTensMemLatO
import Definitions.hex_d7.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceAdjointMatrixIsCoordinateEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PlaceTensor GlobalTheory.PlaceTensor.AdjCoord
variable {D : D7} {v : FinPl D}

theorem GlobalTheory.PlaceTensor.AdjCoord.rdA_conjProj (φ : SplitProj D v) (a : AE D) : rdA (conjProj φ) a = rdA φ (cA D a) := by sorry
