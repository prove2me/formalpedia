-- Prove2me | Theorems.hex_97.hex_99.Thm_PositivityTheory_KCo_avg_off
-- name    : PositivityTheory.KCo.avg_off
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:56:09.219622+00:00
-- url     : https://prove2.me/theorems/9799ad6d-2022-58c8-9952-84266f3af9f2
-- title:
--   KCo: avg off
-- statement:
--   The KCo construction uses the avg off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/PfSurj.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/PfSurj.lean#L26-L27

import Definitions.hex_e6.hex_f0.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_RightOnto
import Definitions.hex_2b.hex_21.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfSurj
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KCo
open GlobalTheory.WeilM GlobalTheory.SplitFlip Matrix ValuativeRel Topology
variable {A : Type} [AddCommGroup A] (L₀ L : AddSubgroup A) [Fintype (L ⧸ L₀.addSubgroupOf L)] {f : A → ℂ}

theorem PositivityTheory.KCo.avg_off (hf : ∀ b ∉ L, f b = 0) {b : A} (hb : b ∉ L) : ∑ q : L ⧸ L₀.addSubgroupOf L, f (b + (q.out : L)) = 0 := by sorry
