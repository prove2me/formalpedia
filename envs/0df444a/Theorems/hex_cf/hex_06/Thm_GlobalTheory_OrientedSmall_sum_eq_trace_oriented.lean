-- Prove2me | Theorems.hex_cf.hex_06.Thm_GlobalTheory_OrientedSmall_sum_eq_trace_oriented
-- name    : GlobalTheory.OrientedSmall.sum_eq_trace_oriented
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:07:27.545988+00:00
-- url     : https://prove2.me/theorems/cf06aad4-759e-594e-81fc-674b0af47236
-- title:
--   Oriented Small: sum eq trace oriented
-- statement:
--   The Oriented Small construction uses the sum eq trace oriented property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SumEqTraceOriented.lean#L24-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SumEqTraceOriented.lean#L24-L33

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_e3.hex_54.Def_Formalism_LocalToGlobal_IndefiniteReal_IndefiniteWeightData
import Definitions.hex_3d.hex_d2.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeTupleStatement
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_1a.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumEqTraceOriented
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct
open GlobalTheory GlobalTheory.OrientedSmall
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {R : Type} [CommRing R] (c : R →+* R) {n m : ℕ}

theorem GlobalTheory.OrientedSmall.sum_eq_trace_oriented (P : Matrix (Fin n) (Fin n) R) (K : Matrix (Fin m) (Fin m) R)
    (x y : Matrix (Fin m) (Fin n) R) :
    ∑ a, ∑ b, ∑ e, ∑ d, P a b * c (y e b) * K e d * x d a = (P * (y.map c)ᵀ * K * x).trace := by sorry
