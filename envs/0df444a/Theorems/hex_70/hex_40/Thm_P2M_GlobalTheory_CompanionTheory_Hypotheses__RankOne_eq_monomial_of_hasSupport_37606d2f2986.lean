-- Prove2me | Theorems.hex_70.hex_40.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__RankOne_eq_monomial_of_hasSupport_37606d2f2986
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__RankOne_eq_monomial_of_hasSupport_37606d2f2986
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:40:09.240596+00:00
-- url     : https://prove2.me/theorems/70401d2b-a7db-5be6-b16f-f8f7996260d4
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Rank One eq monomial of has Support 37606d2f2986: P2 M Global Theory Companion Theory Hypotheses  Rank One eq monomial of has Support 37606d2f2986
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Rank One eq monomial of has Support 37606d2f2986 construction uses the P2 M Global Theory Companion Theory Hypotheses  Rank One eq monomial of has Support 37606d2f2986 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsIrreducibleOfClsGLEqSingle.lean#L368-L384
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsIrreducibleOfClsGLEqSingle.lean#L368-L384

import Mathlib
import Definitions.hex_bc.hex_f8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TotallyDisjointProductIrreducible_1cc3625b64e61d10
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_5b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupercuspidalSupportUniqueGL
import Definitions.hex_ff.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCuspidalSupportIrreducibleSmoothGL
import Definitions.hex_ac.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_4e.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMonomialOfCountZero
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_69.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsIrreducibleOfClsGLEqSingle
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len
import Theorems.hex_c6.hex_24.Thm_GlobalTheory_SmGL_Exponents_Realised_monomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.RankOne
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Published GlobalTheory.JHMult GlobalTheory.LocGL.SupportRing GlobalTheory.LocGL.UnramSupport
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V : Type} [AddCommGroup V] [Module ℂ V]
open MvPolynomial
variable {Z : ∀ Δ : Segment k, IrrCl (GL (Fin (Δ.len * Δ.d)) k)}
  {Ψ : GrothGL k ≃+ MvPolynomial (Segment k) ℤ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__RankOne_eq_monomial_of_hasSupport_37606d2f2986 (hG : GeometricLemma) (hBZ : BernsteinZelevinskyFiniteness)
    (hS : IsSegmentClass k Z) (hΨ : IsProductIso k Ψ)
    (hX : ∀ Δ, Ψ (Finsupp.single ⟨Δ.len * Δ.d, Z Δ⟩ 1) = MvPolynomial.X Δ)
    {x y w : IrrGL k} (hx : x.IsCusp) (hy : y.IsCusp) (hl : ∀ j : ℤ, |j| ≤ 1 → x ≠ y.nu (j : ℂ))
    (hw : HasSupport w.rep ({x} + {y})) :
    ∃ c : ℤ, Ψ (Finsupp.single w 1) =
      monomial (Finsupp.single (Segment.single x hx) 1 + Finsupp.single (Segment.single y hy) 1) c := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«RankOne».«eq_monomial_of_hasSupport» := P2M_GlobalTheory_CompanionTheory_Hypotheses__RankOne_eq_monomial_of_hasSupport_37606d2f2986
