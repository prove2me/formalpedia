-- Prove2me | Theorems.hex_b6.hex_ca.Thm_DiscreteGroups_sglob_LConv_last_ne_zero
-- name    : DiscreteGroups.sglob.LConv.last_ne_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:13:47.51047+00:00
-- url     : https://prove2.me/theorems/b6cabc15-c07c-5a39-a071-a7858141e237
-- title:
--   LConv: last ne zero
-- statement:
--   The LConv construction uses the last ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvBigD.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvBigD.lean#L21-L24

import Definitions.hex_21.hex_e2.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvBigC
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_e7.hex_b5.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvBigD
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.LocLanglands GlobalTheory.Whittaker Filter Topology
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
  {ψ : AddChar k Circle} {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂] {π₁ : Representation ℂ (GL (Fin (m + 1)) k) V₁}
  {π₂ : Representation ℂ (GL (Fin (m + 1)) k) V₂} {l₁ : Module.Dual ℂ V₁} {l₂ : Module.Dual ℂ V₂}

theorem DiscreteGroups.sglob.LConv.last_ne_zero (hm : 0 < m) : Fin.last m ≠ (0 : Fin (m + 1)) := by sorry
