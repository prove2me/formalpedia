-- Prove2me | Theorems.hex_86.hex_56.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_mem_of_cs
-- name    : PositivityTheory.ThKG.LocalRamifiedLeviRestriction.mem_of_cs
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:31:03.755688+00:00
-- url     : https://prove2.me/theorems/86563c1a-6890-514c-9ecc-d231bbdb6e71
-- title:
--   Local Ramified Levi Restriction: mem of cs
-- statement:
--   The Local Ramified Levi Restriction construction uses the mem of cs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/ExistsInvar.lean#L35-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/ExistsInvar.lean#L35-L60

import Definitions.hex_2b.hex_21.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfSurj
import Definitions.hex_b4.hex_94.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_ExistsInvar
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
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.LocalRamifiedLeviRestriction
open GlobalTheory.WeilM Filter Topology ValuativeRel Matrix PositivityTheory.KCo
variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [T2Space V]

theorem PositivityTheory.ThKG.LocalRamifiedLeviRestriction.mem_of_cs {H : AddSubgroup V} (ho : IsOpen (H : Set V)) {f : V → ℂ} (hf : f ∈ SB V) (hi : ∀ h ∈ H, ∀ y, f (y + h) = f y)
    (Z : Submodule ℂ (V → ℂ)) (hZ : ∀ x, f x ≠ 0 → cs H x ∈ Z) : f ∈ Z := by sorry
