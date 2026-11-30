-- Prove2me | Theorems.hex_79.hex_2c.Thm_P2M_GlobalTheory_cohOn_finite__zero_149652da37c5
-- name    : P2M_GlobalTheory_cohOn_finite__zero_149652da37c5
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T21:40:00.229381+00:00
-- url     : https://prove2.me/theorems/792c5117-cfd0-4e97-9fc6-c41a47b643b1
-- title:
--   P2 M Global Theory coh On finite  zero 149652da37c5: P2 M Global Theory coh On finite  zero 149652da37c5
-- statement:
--   The P2 M Global Theory coh On finite  zero 149652da37c5 construction uses the P2 M Global Theory coh On finite  zero 149652da37c5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/SumNegOnePowFinrankEqZero.lean#L234-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/SumNegOnePowFinrankEqZero.lean#L234-L235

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

theorem P2M_GlobalTheory_cohOn_finite__zero_149652da37c5 (h₂ : Module.Finite R (cohOn S.X₂ U 0)) : Module.Finite R (cohOn S.X₁ U 0) := by sorry

alias «GlobalTheory».«cohOn».«finite₁_zero» := P2M_GlobalTheory_cohOn_finite__zero_149652da37c5
