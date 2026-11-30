-- Prove2me | Theorems.hex_d5.hex_e0.Thm_GlobalTheory_LocDualInt_contAction_toZModRep
-- name    : GlobalTheory.LocDualInt.contAction_toZModRep
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:01:28.667469+00:00
-- url     : https://prove2.me/theorems/d5e0bdae-c76a-56f1-a212-48ef800df182
-- title:
--   Loc Dual Int: cont Action to ZMod Rep
-- statement:
--   The Loc Dual Int construction uses the cont Action to ZMod Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteCocyclesQuotientPowSmulModule.lean#L65-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteCocyclesQuotientPowSmulModule.lean#L65-L66

import Mathlib
import Definitions.hex_09.hex_e1.Def_Formalism_WachLatticeTwists_LatticeDualFibres_FibreDualStable
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_30.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FactorMemCocyclesPowQuot
import Definitions.hex_3b.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteH1H2Local
import Definitions.hex_69.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteCocyclesQuotientPowSmulModule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.Gal GlobalTheory.LocDualInt
open Formalism.NG (KO)
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.LocDualInt
variable {R G H Q : Type*} [CommRing R] [Group G] [TopologicalSpace G] [Group H]
  [TopologicalSpace H] [AddCommGroup Q] [Module R Q] [TopologicalSpace Q]
  [IsTopologicalAddGroup Q] [ContinuousConstSMul R Q] (m : ℕ) [Module (ZMod m) Q]
  [ContinuousConstSMul (ZMod m) Q]

theorem GlobalTheory.LocDualInt.contAction_toZModRep (τ : Representation R H Q) (hτ : ContAction τ) :
    ContAction (toZModRep m τ) := by sorry
