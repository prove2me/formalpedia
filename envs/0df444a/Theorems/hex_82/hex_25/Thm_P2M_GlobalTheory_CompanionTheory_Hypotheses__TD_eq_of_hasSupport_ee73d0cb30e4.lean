-- Prove2me | Theorems.hex_82.hex_25.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_eq_of_hasSupport_ee73d0cb30e4
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_eq_of_hasSupport_ee73d0cb30e4
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:52:01.110264+00:00
-- url     : https://prove2.me/theorems/82252a98-3759-5b68-8aef-929ef4863b85
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  TD eq of has Support ee73d0cb30e4: P2 M Global Theory Companion Theory Hypotheses  TD eq of has Support ee73d0cb30e4
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  TD eq of has Support ee73d0cb30e4 construction uses the P2 M Global Theory Companion Theory Hypotheses  TD eq of has Support ee73d0cb30e4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/HasSupportOfIsSubquotientProdIrr.lean#L88-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/HasSupportOfIsSubquotientProdIrr.lean#L88-L130

import Mathlib
import Definitions.hex_bc.hex_f8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TotallyDisjointProductIrreducible_1cc3625b64e61d10
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_5b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupercuspidalSupportUniqueGL
import Definitions.hex_ff.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCuspidalSupportIrreducibleSmoothGL
import Definitions.hex_ac.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HasSupportOfIsSubquotientProdIrr
import Theorems.hex_b1.hex_bb.Thm_GlobalTheory_LocGL_SupportUnique_eq_of_hasSupport

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.TD
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Published GlobalTheory.LocGL.SupportUnique GlobalTheory.SplitRead
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_eq_of_hasSupport_ee73d0cb30e4 (hG : GeometricLemma) (hBZ : BernsteinZelevinskyFiniteness) (N : ℕ) :
    ∀ (x : IrrGL k), x.1 = N → ∀ s t : Multiset (IrrGL k), HasSupport x.rep s → HasSupport x.rep t → s = t := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«TD».«eq_of_hasSupport» := P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_eq_of_hasSupport_ee73d0cb30e4
