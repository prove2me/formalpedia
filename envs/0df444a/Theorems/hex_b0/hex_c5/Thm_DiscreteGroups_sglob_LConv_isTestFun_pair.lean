-- Prove2me | Theorems.hex_b0.hex_c5.Thm_DiscreteGroups_sglob_LConv_isTestFun_pair
-- name    : DiscreteGroups.sglob.LConv.isTestFun_pair
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:53:08.517137+00:00
-- url     : https://prove2.me/theorems/b0c5728c-7a83-52dc-9a66-9743a27d58e7
-- title:
--   LConv: is Test Fun pair
-- statement:
--   The LConv construction uses the is Test Fun pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvSepB.lean#L17-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvSepB.lean#L17-L28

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

theorem DiscreteGroups.sglob.LConv.isTestFun_pair (x y : WT (m := m) ψ) :
    IsTestFun fun g => (starRingEnd ℂ) ((x : GL (Fin m) k → ℂ) g) * (y : GL (Fin m) k → ℂ) g := by sorry
