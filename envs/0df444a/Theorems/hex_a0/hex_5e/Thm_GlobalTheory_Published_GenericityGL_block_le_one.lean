-- Prove2me | Theorems.hex_a0.hex_5e.Thm_GlobalTheory_Published_GenericityGL_block_le_one
-- name    : GlobalTheory.Published.GenericityGL.block_le_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:58:11.265484+00:00
-- url     : https://prove2.me/theorems/a05ea62c-3f98-5c3a-ad41-3e2dd77c53af
-- title:
--   Genericity GL: block le one
-- statement:
--   The Genericity GL construction uses the block le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsGenericIffIsGenericFor.lean#L199-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsGenericIffIsGenericFor.lean#L199-L222

import Mathlib
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_7c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGenericOfIsLocComp
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Definitions.hex_51.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacquetModuleMapInjectiveOfInjective
import Definitions.hex_99.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsGenericIffIsGenericFor_8a4406ca3ef79c9c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Whittaker
open GlobalTheory.Published.GenericityGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.Published.GenericityGL.block_le_one (H : GenericityGL) {ψ : AddChar k Circle} (hc : Continuous ψ) (h1 : ψ ≠ 1) {N c : ℕ} {m : Fin c → ℕ}
    (e : (Σ a, Fin (m a)) ≃ Fin N) {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (Levi k fun a => Fin (m a)) W} (hρ : IsSmooth ρ) {σ : Representation ℂ (GL (Fin N) k) V}
    (hs : IsSubquotient σ (parInd e ρ)) (hg : GlobalTheory.Whittaker.IsGeneric ψ σ) (a : Fin c)
    (ha : ∀ u ∈ unipB k (Fin (m a)), ∀ v, ρ (Pi.mulSingle a u) v = v) : m a ≤ 1 := by sorry
