-- Prove2me | Theorems.hex_7d.hex_52.Thm_DiscreteGroups_sglob_DzRed_FL_right
-- name    : DiscreteGroups.sglob.DzRed.FL_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T22:56:39.418111+00:00
-- url     : https://prove2.me/theorems/7d52119a-1d53-5cea-9e73-cff78b513d48
-- title:
--   Dz Red: FL right
-- statement:
--   The Dz Red construction uses the FL right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/FLRight.lean#L40-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/FLRight.lean#L40-L52

import Mathlib
import Definitions.hex_44.hex_3a.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedF
import Definitions.hex_3c.hex_81.Def_Development_DiscreteGroups_GlobalIrreducibility_DzIsoKO
import Definitions.hex_91.hex_d0.Def_Development_DiscreteGroups_GlobalIrreducibility_FLRight
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.GLp GlobalTheory.GLq GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Whittaker GroundTheory.Automorphic
  GlobalTheory.LocLanglands
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzRed
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {g : ℕ} [Fact g.Prime]
  (i : ℚ_[g] ≃+* w.adicCompletion E) (hi : Continuous i)
  {ψ₀ : AddChar (ZMod g) Circle} {ψ : AddChar (w.adicCompletion E) Circle}
variable {m : ℕ} (τ : FDRep ℂ (Gn g (m + 1))) {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V']
    [Module ℂ V'] (π : Representation ℂ (GL (Fin (m + 1)) (w.adicCompletion E)) V)
    (ρ₀ : Representation ℂ (GL (Fin m) (w.adicCompletion E)) V') (L : Module.Dual ℂ V) (l' : Module.Dual ℂ V')
    (φ : τ →ₗ[ℂ] V)
include hi

theorem DiscreteGroups.sglob.DzRed.FL_right
    (hφ : ∀ (κ : GL (Fin (m + 1)) ℤ_[g]) (x : τ),
      φ (τ.ρ (red g (m + 1) κ) x) = π (Matrix.GeneralLinearGroup.map i.toRingHom (inc g (m + 1) κ)) (φ x))
    (v' : V') (hv' : ∀ x : GL (Fin m) ℤ_[g], (∀ a b : Fin m, a < b → (red g m x : Mt g m) a b = 0) →
      ρ₀ (Matrix.GeneralLinearGroup.map i.toRingHom (inc g m x)) v' = v')
    (x : τ) (h : GL (Fin m) (w.adicCompletion E)) {k : GL (Fin m) (w.adicCompletion E)}
    (hk : k ∈ KOne (w.adicCompletion E) (Fin m)) :
    FL π ρ₀ L l' (φ x) v' (h * k) = FL π ρ₀ L l' (φ x) v' h := by sorry
