-- Prove2me | Theorems.hex_ae.hex_43.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__RankOne_isIrreducible_of_cls_eq_mul_c157e2032441
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__RankOne_isIrreducible_of_cls_eq_mul_c157e2032441
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:40:20.011419+00:00
-- url     : https://prove2.me/theorems/ae4314a0-eb3a-5264-b31e-e40d50fc316d
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Rank One is Irreducible of cls eq mul c157e2032441: P2 M Global Theory Companion Theory Hypotheses  Rank One is Irreducible of cls eq mul c157e2032441
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Rank One is Irreducible of cls eq mul c157e2032441 construction uses the P2 M Global Theory Companion Theory Hypotheses  Rank One is Irreducible of cls eq mul c157e2032441 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsIrreducibleOfClsGLEqSingle.lean#L386-L427
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsIrreducibleOfClsGLEqSingle.lean#L386-L427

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__RankOne_isIrreducible_of_cls_eq_mul_c157e2032441 (hG : GeometricLemma) (hBZ : BernsteinZelevinskyFiniteness)
    (hS : IsSegmentClass k Z) (hΨ : IsProductIso k Ψ)
    (hX : ∀ Δ, Ψ (Finsupp.single ⟨Δ.len * Δ.d, Z Δ⟩ 1) = MvPolynomial.X Δ)
    {x y : IrrGL k} (hx : x.IsCusp) (hy : y.IsCusp) (hl : ∀ j : ℤ, |j| ≤ 1 → x ≠ y.nu (j : ℂ))
    {N : ℕ} {B : Representation ℂ (GL (Fin N) k) V} (hB : HasFiniteLength B) (hsm : IsSmooth B)
    (eB : Ψ (clsGL B hB) = bas Ψ x * bas Ψ y) : B.IsIrreducible := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«RankOne».«isIrreducible_of_cls_eq_mul» := P2M_GlobalTheory_CompanionTheory_Hypotheses__RankOne_isIrreducible_of_cls_eq_mul_c157e2032441
