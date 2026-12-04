-- Prove2me | Theorems.hex_b6.hex_3f.Thm_PositivityTheory_KCo_avg_inv
-- name    : PositivityTheory.KCo.avg_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:56:10.933256+00:00
-- url     : https://prove2.me/theorems/b63fd214-c8c8-5257-9380-41bd28ac526f
-- title:
--   KCo: avg inv
-- statement:
--   The KCo construction uses the avg inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/PfSurj.lean#L13-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/PfSurj.lean#L13-L24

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

theorem PositivityTheory.KCo.avg_inv (hf : ∀ a ∈ L₀, ∀ b, f (b + a) = f b) {a : A} (ha : a ∈ L) (b : A) :
    ∑ q : L ⧸ L₀.addSubgroupOf L, f (b + a + (q.out : L)) = ∑ q : L ⧸ L₀.addSubgroupOf L, f (b + (q.out : L)) := by sorry
