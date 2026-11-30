-- Prove2me | Theorems.hex_b2.hex_be.Thm_DiscreteGroups_sglob_LConv_formI_self_ne_zero
-- name    : DiscreteGroups.sglob.LConv.formI_self_ne_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:53:02.722007+00:00
-- url     : https://prove2.me/theorems/b2becc4b-7128-52d5-abc6-3e642b737a19
-- title:
--   LConv: form I self ne zero
-- statement:
--   The LConv construction uses the form I self ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvSepB.lean#L43-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvSepB.lean#L43-L53

import Mathlib
import Definitions.hex_42.hex_ec.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSepA
import Definitions.hex_5a.hex_b8.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSepB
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
  {ψ : AddChar k Circle}

theorem DiscreteGroups.sglob.LConv.formI_self_ne_zero {I : (GL (Fin m) k → ℂ) →ₗ[ℂ] ℂ} (hI : PosInt I) {x : WT (m := m) ψ} (hx : x ≠ 0) :
    formI ψ I x x ≠ 0 := by sorry
