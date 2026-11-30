-- Prove2me | Theorems.hex_62.hex_b2.Thm_P2M_GlobalTheory_T_exists_continuous_cocycle_lift_of_compatible__cf2691a54c4d
-- name    : P2M_GlobalTheory_T_exists_continuous_cocycle_lift_of_compatible__cf2691a54c4d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:52:41.434345+00:00
-- url     : https://prove2.me/theorems/62b21553-8dd3-4bcb-9da9-370f8069905a
-- title:
--   P2 M Global Theory T exists continuous cocycle lift of compatible  cf2691a54c4d: P2 M Global Theory T exists continuous cocycle lift of compatible  cf2691a54c4d
-- statement:
--   The P2 M Global Theory T exists continuous cocycle lift of compatible  cf2691a54c4d construction uses the P2 M Global Theory T exists continuous cocycle lift of compatible  cf2691a54c4d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsContinuousCocycleLiftOfCompatibleStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsContinuousCocycleLiftOfCompatibleStatement.lean#L10-L11

import Mathlib
import Definitions.hex_6c.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousCocycleLiftOfCompatible
import Mathlib
import Definitions.hex_09.hex_e1.Def_Formalism_WachLatticeTwists_LatticeDualFibres_FibreDualStable
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_30.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FactorMemCocyclesPowQuot
import Definitions.hex_d3.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousCocycleLiftOfCompatibleStatement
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
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_continuous_cocycle_lift_of_compatible__cf2691a54c4d : ∀ {O : Type} [CommRing O] {G : Type} [Group G] [TopologicalSpace G] {M : Type} [AddCommGroup M] [Module O M] [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul O M] [T2Space M] [CompactSpace M] (ρ : Representation O G M) (a : O) (r : ℕ), (∀ n : ℕ, IsOpen ((powSub (M := M) a n : Submodule O M) : Set M)) → (∀ U ∈ nhds (0 : M), ∃ n : ℕ, ((powSub (M := M) a n : Submodule O M) : Set M) ⊆ U) → ∀ w : ℕ → G → M, (∀ k, (fun g => (Submodule.Quotient.mk (w k g) : M ⧸ powSub (M := M) a (r + k))) ∈ Z1 (quotRep ρ a (r + k))) → (∀ k g, w (k + 1) g - w k g ∈ powSub (M := M) a (r + k)) → ∃ e ∈ Z1 ρ, ∀ k g, e g - w k g ∈ powSub (M := M) a (r + k) := by sorry

alias «GlobalTheory».«T».«exists_continuous_cocycle_lift_of_compatible'» := P2M_GlobalTheory_T_exists_continuous_cocycle_lift_of_compatible__cf2691a54c4d
