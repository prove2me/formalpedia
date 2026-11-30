-- Prove2me | Theorems.hex_ce.hex_60.Thm_GlobalTheory_TopSteps_ext_coords
-- name    : GlobalTheory.TopSteps.ext_coords
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:02:44.857141+00:00
-- url     : https://prove2.me/theorems/ce60288e-4019-5848-adba-c31b1d94b92d
-- title:
--   Top Steps: ext coords
-- statement:
--   The Top Steps construction uses the ext coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SmulAdd.lean#L27-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SmulAdd.lean#L27-L80

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_21.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapExactMiddle
import Definitions.hex_30.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmulAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.TopSteps

theorem GlobalTheory.TopSteps.ext_coords {k G : Type} [Field k] [Group G] (A E : Ob k G) (z : G → Fin A.m → k)
    (a : (Fin A.m → k) →ₗ[k] (Fin E.m → k)) (p : (Fin E.m → k) →ₗ[k] (Fin 1 → k)) (e : Fin E.m → k)
    (ha : IsHom A E a) (hp : IsHom E (chr 1) p) (hi : Function.Injective a) (hx : Function.Exact a p)
    (he : p e = fun _ => 1) (hz : ∀ σ, E.ρ σ e = e + a (z σ)) :
    z 1 = 0 ∧ (∀ σ τ, z (σ * τ) = A.ρ σ (z τ) + z σ) ∧
    ∃ r : (Fin E.m → k) →ₗ[k] (Fin A.m → k), (∀ x, r (a x) = x) ∧ r e = 0 ∧
      ∀ σ y, r (E.ρ σ y) = A.ρ σ (r y) + p y 0 • z σ := by sorry
