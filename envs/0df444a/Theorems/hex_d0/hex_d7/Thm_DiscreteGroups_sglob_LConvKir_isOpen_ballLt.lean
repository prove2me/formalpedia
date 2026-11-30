-- Prove2me | Theorems.hex_d0.hex_d7.Thm_DiscreteGroups_sglob_LConvKir_isOpen_ballLt
-- name    : DiscreteGroups.sglob.LConvKir.isOpen_ballLt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:43:29.310301+00:00
-- url     : https://prove2.me/theorems/d0d75100-a677-528b-adce-c908a2b04588
-- title:
--   LConv Kir: is Open ball Lt
-- statement:
--   The LConv Kir construction uses the is Open ball Lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvKirB.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvKirB.lean#L28-L29

import Mathlib
import Definitions.hex_bc.hex_65.Def_Development_DiscreteGroups_GlobalIrreducibility_InHCorner
import Definitions.hex_68.hex_e8.Def_GroundTheory_GlobalFields_TateThesis_NoSmallSubgroups
import Definitions.hex_6c.hex_9f.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvKirB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands ValuativeRel Filter Topology
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvKir
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}

theorem DiscreteGroups.sglob.LConvKir.isOpen_ballLt (γ : (ValueGroupWithZero k)ˣ) : IsOpen ((ballLt γ : AddSubgroup k) : Set k) := by sorry
