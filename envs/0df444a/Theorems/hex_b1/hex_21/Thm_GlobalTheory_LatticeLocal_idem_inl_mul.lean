-- Prove2me | Theorems.hex_b1.hex_21.Thm_GlobalTheory_LatticeLocal_idem_inl_mul
-- name    : GlobalTheory.LatticeLocal.idem_inl_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:57:02.749939+00:00
-- url     : https://prove2.me/theorems/b121f1f9-69a4-5e22-9322-5922cbb87531
-- title:
--   Lattice Local: idem inl mul
-- statement:
--   The Lattice Local construction uses the idem inl mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilMatrixComponentAtPlaceMemCompletedLattice.lean#L35-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilMatrixComponentAtPlaceMemCompletedLattice.lean#L35-L41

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

theorem GlobalTheory.LatticeLocal.idem_inl_mul (v : FinPl D) (α : Af D.host.F) (m : D.host.E) :
    idem D (.inl v) * (pairA D.host.F 0 α ⊗ₜ[D.host.F] m) =
      pairA D.host.F 0 (singleV D.host.F v 1 * α) ⊗ₜ[D.host.F] m := by sorry
