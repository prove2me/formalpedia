-- Prove2me | Theorems.hex_55.hex_51.Thm_GlobalTheory_SplitLatticeHalves_splitLattice
-- name    : GlobalTheory.SplitLatticeHalves.splitLattice
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:26:22.107692+00:00
-- url     : https://prove2.me/theorems/55515114-cfbf-5168-b6a1-ce81abd0e7e9
-- title:
--   Split Lattice Halves: split Lattice
-- statement:
--   The Split Lattice Halves construction uses the split Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SplitPlaceThetaLatticeHalvesSelfDualFrames.lean#L17-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SplitPlaceThetaLatticeHalvesSelfDualFrames.lean#L17-L29

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_71.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsMaxValuationIdealSplitPlaceAndConjugateStatement
import Definitions.hex_61.hex_16.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceColumnMemCompletedLatticeIffFrameIntegStatement
import Definitions.hex_52.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjPartMemCompletedSelfDualLatticeIffSplitPlaceStatement
import Definitions.hex_cb.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceHomLatticeEntriesBoundedByIdealValuatiStatement
import Definitions.hex_51.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceBoundedMatrixFromHalfHomLatticeStatement
import Definitions.hex_b3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceAdjointMatrixHomLatticeBoundedConjugatStatement
import Definitions.hex_0c.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugatePlaceBoundedMatrixFromConjugateHalfHomLStatement
import Definitions.hex_1d.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceThetaLatticeHalvesSelfDualFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitLatticeHalves

theorem GlobalTheory.SplitLatticeHalves.splitLattice : ∀ D : D7, SplitLattice D := by sorry
