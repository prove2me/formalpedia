-- Prove2me | Theorems.hex_bb.hex_a5.Thm_GlobalTheory_LatticeLocal_wAt_zero
-- name    : GlobalTheory.LatticeLocal.wAt_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T08:25:06.925151+00:00
-- url     : https://prove2.me/theorems/bba5dbed-a4c8-5769-86eb-8a438fae8c8e
-- title:
--   Lattice Local: w At zero
-- statement:
--   The Lattice Local construction uses the w At zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilMatrixComponentAtPlaceMemCompletedLattice.lean#L58-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilMatrixComponentAtPlaceMemCompletedLattice.lean#L58-L60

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
variable {D : D7}

theorem GlobalTheory.LatticeLocal.wAt_zero {m n : ℕ} (p : Place D) : wAt p (0 : Mx D m n) = 0 := by sorry
