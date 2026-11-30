-- Prove2me | Theorems.hex_a9.hex_0d.Thm_Formalism_L2_SG_LsDatumB_hasSum_rst
-- name    : Formalism.L2.SG.LsDatumB.hasSum_rst
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:31:08.30997+00:00
-- url     : https://prove2.me/theorems/a90df8d2-cfa5-5088-8f1e-6b0794930cff
-- title:
--   Ls Datum B: has Sum rst
-- statement:
--   The Ls Datum B construction uses the has Sum rst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LsDatumB.lean#L29-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LsDatumB.lean#L29-L61

import Definitions.hex_53.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportProposition
import Definitions.hex_44.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LsDatumB
open scoped BigOperators
open Classical
variable {ι : Type*} {X : ι → Type*}

theorem Formalism.L2.SG.LsDatumB.hasSum_rst (x0 : ∀ p, X p) (f : ∀ p, X p → ℂ) (a : ι → ℂ) (S : Finset ι)
    (hoff : ∀ p ∉ S, ∀ x, f p x = if x = x0 p then 1 else 0)
    (hf : ∀ p ∈ S, HasSum (f p) (a p)) (hn : ∀ p ∈ S, Summable fun x => ‖f p x‖) :
    HasSum (fun x : Rst x0 => ∏ᶠ p, f p (x.1 p)) (∏ p ∈ S, a p) := by sorry
