-- Prove2me | Theorems.hex_b5.hex_59.Thm_GlobalTheory_PairingOpNorm_pairing_eq
-- name    : GlobalTheory.PairingOpNorm.pairing_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:27:48.126944+00:00
-- url     : https://prove2.me/theorems/b5599090-36f1-5a85-a729-50bc97e12241
-- title:
--   Pairing Op Norm: pairing eq
-- statement:
--   The Pairing Op Norm construction uses the pairing eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OpNormAtPairingSqLeOfValueBound.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OpNormAtPairingSqLeOfValueBound.lean#L12-L19

import Mathlib
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeightedNormSquareRows
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OrthogonalNormSquareSum
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_79.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpNormAtPairingSqLeOfValueBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColRows
open GlobalTheory GlobalTheory.PairingOpNorm
open Matrix

theorem GlobalTheory.PairingOpNorm.pairing_eq {K : Type} [Field K] (c n : ℕ) (g : (Fin c → K) →ₗ[K] Module.Dual K (Fin n → K))
    (y : Fin c → K) (F : Fin n → K) :
    g y F = F ⬝ᵥ (LinearMap.toMatrix (Pi.basisFun K (Fin c)) (Pi.basisFun K (Fin n)).dualBasis g *ᵥ y) := by sorry
