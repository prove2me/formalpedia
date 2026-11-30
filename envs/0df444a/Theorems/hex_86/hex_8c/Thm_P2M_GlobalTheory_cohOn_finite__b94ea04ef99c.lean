-- Prove2me | Theorems.hex_86.hex_8c.Thm_P2M_GlobalTheory_cohOn_finite__b94ea04ef99c
-- name    : P2M_GlobalTheory_cohOn_finite__b94ea04ef99c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T21:41:57.767854+00:00
-- url     : https://prove2.me/theorems/868cb5df-27db-4543-b675-6d24eb5b9de9
-- title:
--   P2 M Global Theory coh On finite  b94ea04ef99c: P2 M Global Theory coh On finite  b94ea04ef99c
-- statement:
--   The P2 M Global Theory coh On finite  b94ea04ef99c construction uses the P2 M Global Theory coh On finite  b94ea04ef99c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/SumNegOnePowFinrankEqZero.lean#L222-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/SumNegOnePowFinrankEqZero.lean#L222-L224

import Mathlib
import Definitions.hex_66.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_HdimEqZeroOfSubsingleton
import Definitions.hex_56.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapFOneInjectiveOfSectionsSurjective
import Definitions.hex_47.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SumNegOnePowFinrankEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Module
universe t v u
noncomputable section
open GlobalTheory
variable {X : Scheme.{u}}
open GlobalTheory.cohOn
variable (R : Type v) [CommRing R] [Algebra R Γ(X, ⊤)]
  {S : ShortComplex X.Modules} (hS : S.ShortExact)
variable (U : X.Opens) (n : ℕ)
include hS
variable [IsNoetherianRing R]

theorem P2M_GlobalTheory_cohOn_finite__b94ea04ef99c (h₁ : Module.Finite R (cohOn S.X₁ U n)) (h₃ : Module.Finite R (cohOn S.X₃ U n)) :
    Module.Finite R (cohOn S.X₂ U n) := by sorry

alias «GlobalTheory».«cohOn».«finite₂» := P2M_GlobalTheory_cohOn_finite__b94ea04ef99c
