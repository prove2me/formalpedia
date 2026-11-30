-- Prove2me | Theorems.hex_bc.hex_6a.Thm_DiscreteGroups_sglob_LConv_Wf_smul
-- name    : DiscreteGroups.sglob.LConv.Wf_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:27:11.139638+00:00
-- url     : https://prove2.me/theorems/bc6ab59c-082a-5247-876a-994975808d99
-- title:
--   LConv: Wf smul
-- statement:
--   The LConv construction uses the Wf smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvSepW.lean#L66-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvSepW.lean#L66-L70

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

theorem DiscreteGroups.sglob.LConv.Wf_smul (hI : PosInt I) (hB : IsInvForm (rhoW ψ) B) (a : ℂ) (y : WT (m := m) ψ) :
    Wf ψ hψ I B (a • y) = (starRingEnd ℂ) a • Wf ψ hψ I B y := by sorry
