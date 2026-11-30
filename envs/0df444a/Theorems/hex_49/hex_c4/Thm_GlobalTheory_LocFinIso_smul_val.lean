-- Prove2me | Theorems.hex_49.hex_c4.Thm_GlobalTheory_LocFinIso_smul_val
-- name    : GlobalTheory.LocFinIso.smul_val
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:01:22.322921+00:00
-- url     : https://prove2.me/theorems/49c49b3d-b2bd-56d9-9efc-724f63872554
-- title:
--   Loc Fin Iso: smul val
-- statement:
--   The Loc Fin Iso construction uses the smul val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToEndDApply.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToEndDApply.lean#L34-L38

import Mathlib
import Definitions.hex_59.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToEndDApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LocFinIso
variable {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : G →* Module.End ℂ V) (D : Submodule ℂ V) (K : Set G) (h1 : (1 : G) ∈ K)
    (hmul : ∀ k ∈ K, ∀ k' ∈ K, k * k' ∈ K) (hst : ∀ k ∈ K, ∀ x ∈ D, ρ k x ∈ D)

theorem GlobalTheory.LocFinIso.smul_val (a : MonoidAlgebra ℂ (subK K h1 hmul)) (u : (repD ρ D K h1 hmul hst).asModule) :
    (((repD ρ D K h1 hmul hst).asModuleEquiv (a • u) : D) : V) =
      ∑ κ ∈ a.coeff.support, a.coeff κ • ρ κ (((repD ρ D K h1 hmul hst).asModuleEquiv u : D) : V) := by sorry
