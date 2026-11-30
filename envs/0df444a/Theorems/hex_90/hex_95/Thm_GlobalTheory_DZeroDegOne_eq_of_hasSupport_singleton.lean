-- Prove2me | Theorems.hex_90.hex_95.Thm_GlobalTheory_DZeroDegOne_eq_of_hasSupport_singleton
-- name    : GlobalTheory.DZeroDegOne.eq_of_hasSupport_singleton
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:02:24.912532+00:00
-- url     : https://prove2.me/theorems/90956ffb-0c64-564e-a3c7-0679b79a6b26
-- title:
--   DZero Deg One: eq of has Support singleton
-- statement:
--   The DZero Deg One construction uses the eq of has Support singleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqOfHasSupportSingleton.lean#L15-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqOfHasSupportSingleton.lean#L15-L30

import Mathlib
import Definitions.hex_ad.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDZHeckeGen
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
import Definitions.hex_81.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOfHasSupportSingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel GlobalTheory.LocGL GlobalTheory.SplitWeil GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.GenericUnitary GlobalTheory.KTypeTest GlobalTheory.KTypeDatum GlobalTheory.DZero
  GlobalTheory.DZeroHecke
open GlobalTheory GlobalTheory.DZeroDegOne
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.DZeroDegOne.eq_of_hasSupport_singleton {y z : IrrGL k} (h : HasSupport y.rep {z}) : y = z := by sorry
