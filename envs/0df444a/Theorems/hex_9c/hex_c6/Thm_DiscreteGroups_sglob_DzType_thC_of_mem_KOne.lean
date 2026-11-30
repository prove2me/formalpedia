-- Prove2me | Theorems.hex_9c.hex_c6.Thm_DiscreteGroups_sglob_DzType_thC_of_mem_KOne
-- name    : DiscreteGroups.sglob.DzType.thC_of_mem_KOne
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:57:32.384858+00:00
-- url     : https://prove2.me/theorems/9cc606eb-098d-5c86-a7c7-3f9976f0d4ae
-- title:
--   Dz Type: th C of mem KOne
-- statement:
--   The Dz Type construction uses the th C of mem KOne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGenFun.lean#L52-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGenFun.lean#L52-L61

import Mathlib
import Definitions.hex_8f.hex_e6.Def_Development_DiscreteGroups_GlobalIrreducibility_CellVecFixed
import Definitions.hex_48.hex_16.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenCpt
import Definitions.hex_e6.hex_94.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenLin
import Definitions.hex_c0.hex_f0.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenFun
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.SplitWeil ValuativeRel Matrix MeasureTheory
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}

theorem DiscreteGroups.sglob.DzType.thC_of_mem_KOne (ψ : AddChar k Circle) (hψ : ∀ x, valuation k x < 1 → ψ x = 1) {c : GL (Fin m) k}
    (hc : c ∈ KOne k (Fin m)) : thC ψ c = 1 := by sorry
