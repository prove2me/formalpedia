-- Prove2me | Theorems.hex_5b.hex_ff.Thm_GlobalTheory_WeylMinorDual_tensorLat_map_mul
-- name    : GlobalTheory.WeylMinorDual.tensorLat_map_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:54:36.311328+00:00
-- url     : https://prove2.me/theorems/5bff5cf4-6711-5d20-beab-db94a09bcb3d
-- title:
--   Weyl Minor Dual: tensor Lat map mul
-- statement:
--   The Weyl Minor Dual construction uses the tensor Lat map mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualWeylEqSpanColProd.lean#L240-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualWeylEqSpanColProd.lean#L240-L255

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_04.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardWeylLatticesFockDual
import Definitions.hex_42.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualWeylEqSpanColProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.WeylMinorDual
open Formalism.GradedWeylDivisibility

theorem GlobalTheory.WeylMinorDual.tensorLat_map_mul {R K : Type} [CommRing R] [Field K] [Algebra R K] {S : Type} [Fintype S] {n : ℕ}
    (M : S → Submodule R (MvPolynomial (Fin n × Fin n) K)) (E : S → MvPolynomial (Fin n × Fin n) K) :
    tensorLat R K (fun s => (M s).map (LinearMap.mulRight R (E s))) =
      (tensorLat R K M).map (LinearMap.mulRight R (ten E)) := by sorry
