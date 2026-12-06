-- Prove2me | Theorems.hex_8e.hex_f4.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_occurs_of_prod__59d0b69d0fed
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_occurs_of_prod__59d0b69d0fed
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:52:52.691172+00:00
-- url     : https://prove2.me/theorems/8ef4eba3-9d7e-5e3d-8954-043c4a90be2d
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  TD occurs of prod  59d0b69d0fed: P2 M Global Theory Companion Theory Hypotheses  TD occurs of prod  59d0b69d0fed
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  TD occurs of prod  59d0b69d0fed construction uses the P2 M Global Theory Companion Theory Hypotheses  TD occurs of prod  59d0b69d0fed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsIrreducibleOfJhMultEqOne.lean#L190-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsIrreducibleOfJhMultEqOne.lean#L190-L212

import Mathlib
import Definitions.hex_2d.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSubquotientCompMulSingle
import Definitions.hex_ec.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsClassificationCuspidalSupport
import Definitions.hex_ce.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsDistinctCuspidalPairEmbedding
import Definitions.hex_33.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicProductEquivProductOfPartitionStatement
import Definitions.hex_e2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalPairIrreducibleProduct
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_86.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsIrreducibleOfJhMultEqOne
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Published GlobalTheory.LocGL.SupportUnique GlobalTheory.SplitRead GlobalTheory.JHMult
set_option synthInstance.maxHeartbeats 400000
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W Y : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_occurs_of_prod__59d0b69d0fed (hG : GeometricLemma) (hBZ : BernsteinZelevinskyFiniteness) {d : Fin 2 → ℕ}
    (p : ∀ i, Irr k (d i)) {A : Fin 2 → Multiset (IrrGL k)} (hA : ∀ i, HasSupport (p i).π (A i))
    (hAB : ∀ x ∈ A 0, x ∉ A 1) (e : (Σ i, Fin (d i)) ≃ Fin (d 0 + d 1)) (Q : Irr k (d 0 + d 1))
    (hQ : IsSubquotient Q.π (multiProd e fun i => (p i).π))
    (F₀ : SmRep (GL (Fin (d 0)) k)) (F₁ : SmRep (GL (Fin (d 1)) k))
    (hF₀ : ∀ y : IrrRep (GL (Fin (d 0)) k), IsSubquotient y.ρ F₀.ρ → HasSupport y.ρ (A 0))
    (hF₁ : ∀ y : IrrRep (GL (Fin (d 1)) k), IsSubquotient y.ρ F₁.ρ → HasSupport y.ρ (A 1))
    (φ : Q.π.IntertwiningMap (prod₂ F₀.ρ F₁.ρ)) (hφ : Function.Injective φ) :
    IsSubquotient (piTensor fun i => (p i).π) (jac e Q.π) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«TD».«occurs_of_prod₂» := P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_occurs_of_prod__59d0b69d0fed
