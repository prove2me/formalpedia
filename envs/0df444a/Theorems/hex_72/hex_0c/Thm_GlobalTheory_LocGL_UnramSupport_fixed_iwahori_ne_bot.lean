-- Prove2me | Theorems.hex_72.hex_0c.Thm_GlobalTheory_LocGL_UnramSupport_fixed_iwahori_ne_bot
-- name    : GlobalTheory.LocGL.UnramSupport.fixed_iwahori_ne_bot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:46:03.455351+00:00
-- url     : https://prove2.me/theorems/720cb9ad-a558-56b9-9497-41a914cfcef1
-- title:
--   Unram Support: fixed iwahori ne bot
-- statement:
--   The Unram Support construction uses the fixed iwahori ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMonomialOfCountZero.lean#L261-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMonomialOfCountZero.lean#L261-L358

import Mathlib
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LengthFilterFinRange
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_ab.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelCasselmanHolds
import Definitions.hex_cc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ShuffleCountLinearIndependentClasses
import Definitions.hex_ae.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JordanHolderMultiplicityNormalizedBorelJacquetUn
import Definitions.hex_4e.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMonomialOfCountZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
open GlobalTheory GlobalTheory.LocGL GlobalTheory.LocGL.UnramSupport
open ValuativeRel GlobalTheory.SplitWeil GlobalTheory.SmGL.Exponents GlobalTheory.SmGL.Segment

theorem GlobalTheory.LocGL.UnramSupport.fixed_iwahori_ne_bot : GlobalTheory.Published.GeometricLemma → GlobalTheory.Published.ZelevinskyPolynomialRing →
    GlobalTheory.Published.BernsteinZelevinskyFiniteness →
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ)
    (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V),
    IsSmooth π → π.IsIrreducible → (∀ s : Multiset (IrrGL k), HasSupport π s → ∀ y ∈ s, y.IsUnramChar) →
      fixed π (iwahori k (Fin n)) ≠ ⊥ := by sorry
