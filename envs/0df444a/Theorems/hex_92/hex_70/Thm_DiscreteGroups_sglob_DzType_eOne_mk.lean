-- Prove2me | Theorems.hex_92.hex_70.Thm_DiscreteGroups_sglob_DzType_eOne_mk
-- name    : DiscreteGroups.sglob.DzType.eOne_mk
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:35:08.876135+00:00
-- url     : https://prove2.me/theorems/927086bf-0fe0-57b0-8def-212b9ad8c951
-- title:
--   Dz Type: e One mk
-- statement:
--   The Dz Type construction uses the e One mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGenVec.lean#L16-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGenVec.lean#L16-L16

import Mathlib
import Definitions.hex_05.hex_b1.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenDefs
import Definitions.hex_3e.hex_e7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenMat
import Definitions.hex_ae.hex_50.Def_Development_DiscreteGroups_GlobalIrreducibility_ValuationUnitriLt
import Definitions.hex_1b.hex_f7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.SplitWeil ValuativeRel Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}

theorem DiscreteGroups.sglob.DzType.eOne_mk (a : Fin m) (i : Fin 1) : eOne m ⟨a, i⟩ = a := by sorry

attribute [defeq] DiscreteGroups.sglob.DzType.eOne_mk
