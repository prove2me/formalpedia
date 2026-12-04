-- Prove2me | Theorems.hex_bb.hex_13.Thm_GlobalTheory_AdSpan_map_mul_eq_zero_iff
-- name    : GlobalTheory.AdSpan.map_mul_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:53:01.513133+00:00
-- url     : https://prove2.me/theorems/bb138fb4-ac4a-5121-a5b2-3f5c5cad57d1
-- title:
--   Ad Span: map mul eq zero iff
-- statement:
--   The Ad Span construction uses the map mul eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TraceInverseGramConjSmulEq.lean#L226-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TraceInverseGramConjSmulEq.lean#L226-L238

import Mathlib
import Definitions.hex_22.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RevPosRevPos
import Definitions.hex_a7.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsVolumeTransportOfLatticeIsometry
import Definitions.hex_d2.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TraceInverseGramConjSmulEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdSpan
variable {D : D7}
variable (S T : HSp D) (b : Module.Basis (Fin S.rank) D.host.E S.V)
set_option synthInstance.maxHeartbeats 200000

theorem GlobalTheory.AdSpan.map_mul_eq_zero_iff {R : Type*} [Ring R] {m n : ℕ} (φ : AE D →+* R) (x : Matrix (Fin m) (Fin n) (AE D))
    (P Pi : Matrix (Fin n) (Fin n) D.host.E) (h : Pi * P = 1) :
    (x * Pi.map (incA D)).map φ = 0 ↔ x.map φ = 0 := by sorry
