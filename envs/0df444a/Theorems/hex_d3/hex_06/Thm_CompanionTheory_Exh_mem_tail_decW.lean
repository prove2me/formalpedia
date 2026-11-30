-- Prove2me | Theorems.hex_d3.hex_06.Thm_CompanionTheory_Exh_mem_tail_decW
-- name    : CompanionTheory.Exh.mem_tail_decW
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:55:03.68669+00:00
-- url     : https://prove2.me/theorems/d306a140-648a-55f2-8329-c27186f794fc
-- title:
--   Exh: mem tail dec W
-- statement:
--   The Exh construction uses the mem tail dec W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/CuspidalExhaustion/JuxtSwap.lean#L43-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/CuspidalExhaustion/JuxtSwap.lean#L43-L51

import Definitions.hex_78.hex_e9.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_JuxtDefs
import Definitions.hex_d8.hex_5c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CuspidalTwistInjectiveImports
import Definitions.hex_b4.hex_30.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_JuxtSwap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M
open CompanionTheory CompanionTheory.Exh
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem CompanionTheory.Exh.mem_tail_decW (Δ : Segment k) (x : IrrGL k) (hx : x ∈ (decW Δ).tail) :
    ∃ j : ℕ, j + 2 ≤ Δ.len ∧ x = Δ.first.nu (j : ℂ) := by sorry
