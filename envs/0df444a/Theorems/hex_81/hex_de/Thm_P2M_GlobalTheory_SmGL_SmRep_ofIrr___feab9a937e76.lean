-- Prove2me | Theorems.hex_81.hex_de.Thm_P2M_GlobalTheory_SmGL_SmRep_ofIrr___feab9a937e76
-- name    : P2M_GlobalTheory_SmGL_SmRep_ofIrr___feab9a937e76
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:23:25.836136+00:00
-- url     : https://prove2.me/theorems/81de062f-06b8-53c5-bf78-9826ab87e70d
-- title:
--   P2 M Global Theory Sm GL Sm Rep of Irr   feab9a937e76: P2 M Global Theory Sm GL Sm Rep of Irr   feab9a937e76
-- statement:
--   The P2 M Global Theory Sm GL Sm Rep of Irr   feab9a937e76 construction uses the P2 M Global Theory Sm GL Sm Rep of Irr   feab9a937e76 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SmRep.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SmRep.lean#L24-L25

import Mathlib
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_e2.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL
open GlobalTheory GlobalTheory.SmGL
attribute [instance] SmRep.acg SmRep.mod

theorem P2M_GlobalTheory_SmGL_SmRep_ofIrr___feab9a937e76 {G : Type} [Group G] [TopologicalSpace G] (σ : IrrRep G) :
    (SmRep.ofIrr σ).ρ = σ.ρ := by sorry

alias «GlobalTheory».«SmGL».«SmRep».«ofIrr_ρ» := P2M_GlobalTheory_SmGL_SmRep_ofIrr___feab9a937e76

attribute [defeq] P2M_GlobalTheory_SmGL_SmRep_ofIrr___feab9a937e76
