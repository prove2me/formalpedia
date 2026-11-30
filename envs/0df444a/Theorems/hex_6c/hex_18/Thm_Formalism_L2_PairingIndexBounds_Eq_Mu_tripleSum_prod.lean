-- Prove2me | Theorems.hex_6c.hex_18.Thm_Formalism_L2_PairingIndexBounds_Eq_Mu_tripleSum_prod
-- name    : Formalism.L2.PairingIndexBounds.Eq.Mu.tripleSum_prod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:28:28.630134+00:00
-- url     : https://prove2.me/theorems/6c18b5e2-cfaf-57c2-a8bc-42e0677650e5
-- title:
--   Mu: triple Sum prod
-- statement:
--   The Mu construction uses the triple Sum prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/TripleSumIndependence/TripleSumIndep.lean#L178-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/TripleSumIndependence/TripleSumIndep.lean#L178-L221

import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_d0.hex_0a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RepsProd
import Definitions.hex_78.hex_82.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_TripleSumIndependence_TripleSumIndep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.Mu
open Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {H : Sesq V} {α : V → ℂ} {Λ₁ Λ₂ Λ₃ : AddSubgroup V}

theorem Formalism.L2.PairingIndexBounds.Eq.Mu.tripleSum_prod (hT : TripleData H α Λ₁ Λ₂ Λ₃) (p : V →+ V) (hporth : ∀ x y, H (p x) (y - p y) = 0)
    (hp1 : ∀ x ∈ Λ₁, p x ∈ Λ₁) {A₂ A₃ B₂ B₃ : Finset V} (hA₂ : ∀ x ∈ A₂, x ∈ partP p Λ₂)
    (hA₃ : ∀ x ∈ A₃, x ∈ partP p Λ₃) (hB₂ : ∀ x ∈ B₂, x ∈ partQ p Λ₂) (hB₃ : ∀ x ∈ B₃, x ∈ partQ p Λ₃) :
    tripleSum H α Λ₁ ((A₂ ×ˢ B₂).image fun w => w.1 + w.2) ((A₃ ×ˢ B₃).image fun w => w.1 + w.2)
      = tripleSum H α Λ₁ A₂ A₃ * tripleSum H α Λ₁ B₂ B₃ := by sorry
