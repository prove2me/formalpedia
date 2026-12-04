-- Prove2me | Theorems.hex_60.hex_f1.Thm_DiscreteGroups_sglob_DzRed_cellFun_lower
-- name    : DiscreteGroups.sglob.DzRed.cellFun_lower
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:54:40.467981+00:00
-- url     : https://prove2.me/theorems/60f134c8-d8fd-5be7-a2bb-6922ff67783e
-- title:
--   Dz Red: cell Fun lower
-- statement:
--   The Dz Red construction uses the cell Fun lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedLift.lean#L85-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedLift.lean#L85-L94

import Mathlib
import Definitions.hex_2c.hex_2e.Def_Development_DiscreteGroups_GlobalIrreducibility_SuppConst
import Definitions.hex_6d.hex_5f.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedMat
import Definitions.hex_66.hex_57.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedLift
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
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzRed
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {g : ℕ} [Fact g.Prime]
  (i : ℚ_[g] ≃+* w.adicCompletion E) (hi : Continuous i)
  {ψ₀ : AddChar (ZMod g) Circle} {ψ : AddChar (w.adicCompletion E) Circle}

theorem DiscreteGroups.sglob.DzRed.cellFun_lower {m : ℕ} {V' : Type} [AddCommGroup V'] [Module ℂ V']
    (ρ₀ : Representation ℂ (GL (Fin m) (w.adicCompletion E)) V') (l' : Module.Dual ℂ V') (v' : V')
    (hv' : ∀ x : GL (Fin m) ℤ_[g], (∀ a b : Fin m, a < b → (red g m x : Mt g m) a b = 0) →
      ρ₀ (Matrix.GeneralLinearGroup.map i.toRingHom (inc g m x)) v' = v')
    (s : Gn g m → GL (Fin m) ℤ_[g]) (hs : ∀ κ, red g m (s κ) = κ) (x b : Gn g m)
    (hb : ∀ a c : Fin m, a < c → (b : Mt g m) a c = 0) :
    cellFun i ρ₀ l' v' s (x * b) = cellFun i ρ₀ l' v' s x := by sorry
