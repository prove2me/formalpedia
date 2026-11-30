-- Prove2me | Theorems.hex_9d.hex_a3.Thm_DiscreteGroups_sglob_LConv_isSmooth_tau
-- name    : DiscreteGroups.sglob.LConv.isSmooth_tau
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:08:59.595276+00:00
-- url     : https://prove2.me/theorems/9da3d80e-8e0e-52a1-8340-99bbd3310ba9
-- title:
--   LConv: is Smooth tau
-- statement:
--   The LConv construction uses the is Smooth tau property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvSepT.lean#L47-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvSepT.lean#L47-L64

import Mathlib
import Definitions.hex_96.hex_47.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSepR
import Definitions.hex_74.hex_5e.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSepT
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
  {B : WT (m := m) ψ →ₗ⋆[ℂ] WT (m := m) ψ →ₗ[ℂ] ℂ} (hI : PosInt I) (hB : IsInvForm (rhoW ψ) B)

theorem DiscreteGroups.sglob.LConv.isSmooth_tau : IsSmooth (tauRep hψ hI hB) := by sorry
