-- Prove2me | Theorems.hex_87.hex_a8.Thm_DiscreteGroups_sglob_DzRed_phi_invT
-- name    : DiscreteGroups.sglob.DzRed.phi_invT
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:07:39.67009+00:00
-- url     : https://prove2.me/theorems/87a8ce6b-4ab0-5ab1-8551-47a0fe0fdc0d
-- title:
--   Dz Red: phi inv T
-- statement:
--   The Dz Red construction uses the phi inv T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedF.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedF.lean#L28-L34

import Mathlib
import Definitions.hex_92.hex_6a.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsFunctionalNe
import Definitions.hex_44.hex_3a.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedF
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

theorem DiscreteGroups.sglob.DzRed.phi_invT {n : ℕ} (κ : GL (Fin n) ℤ_[g]) :
    Matrix.GeneralLinearGroup.map i.toRingHom (inc g n (GlobalTheory.CuspRep.invT n ℤ_[g] κ)) =
      GlobalTheory.CuspRep.invT n _ (Matrix.GeneralLinearGroup.map i.toRingHom (inc g n κ)) := by sorry
