-- Prove2me | Theorems.hex_5d.hex_e4.Thm_DiscreteGroups_sglob_LConv_lam_eq_zero
-- name    : DiscreteGroups.sglob.LConv.lam_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:27:10.722059+00:00
-- url     : https://prove2.me/theorems/5de482a0-76e5-55fe-9a50-9432c2a3a359
-- title:
--   LConv: lam eq zero
-- statement:
--   The LConv construction uses the lam eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvSepW.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvSepW.lean#L37-L41

import Mathlib
import Definitions.hex_63.hex_58.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSepL
import Definitions.hex_de.hex_3d.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSepW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.LocLanglands GlobalTheory.Whittaker Topology
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
  {ψ : AddChar k Circle} (hψ : Continuous ψ) {I : (GL (Fin m) k → ℂ) →ₗ[ℂ] ℂ}
  {B : WT (m := m) ψ →ₗ⋆[ℂ] WT (m := m) ψ →ₗ[ℂ] ℂ}
include hψ

theorem DiscreteGroups.sglob.LConv.lam_eq_zero (hI : PosInt I) (hB : IsInvForm (rhoW ψ) B) {z : WT (m := m) ψ} (hz : B z z = 0)
    (g : GL (Fin m) k) : lam ψ hψ I B (rhoW ψ g z) = 0 := by sorry
