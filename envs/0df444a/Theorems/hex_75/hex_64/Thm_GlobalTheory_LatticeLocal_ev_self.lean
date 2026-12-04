-- Prove2me | Theorems.hex_75.hex_64.Thm_GlobalTheory_LatticeLocal_ev_self
-- name    : GlobalTheory.LatticeLocal.ev_self
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:16:49.028155+00:00
-- url     : https://prove2.me/theorems/7564b553-1a89-5dfd-9f70-1c1887f31979
-- title:
--   Lattice Local: ev self
-- statement:
--   The Lattice Local construction uses the ev self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilMatrixComponentAtPlaceMemCompletedLattice.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilMatrixComponentAtPlaceMemCompletedLattice.lean#L14-L18

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilMatrixComponentAtPlaceMemCompletedLattice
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
open GlobalTheory GlobalTheory.LatticeLocal
variable (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.LatticeLocal.ev_self (v : HeightOneSpectrum (𝓞 F)) : evalV F v (singleV F v 1) = 1 := by sorry
