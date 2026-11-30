-- Prove2me | Theorems.hex_68.hex_6c.Thm_PositivityTheory_NCmp_cap_eq_qdet
-- name    : PositivityTheory.NCmp.cap_eq_qdet
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:30:09.770031+00:00
-- url     : https://prove2.me/theorems/686c8f52-0478-5061-b61c-213346aefe6c
-- title:
--   NCmp: cap eq qdet
-- statement:
--   The NCmp construction uses the cap eq qdet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SatakeConjugation/CapEqQdet.lean#L4-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SatakeConjugation/CapEqQdet.lean#L4-L8

import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_5d.hex_02.Def_Development_WeilBound_CoreStatements_SatakeConjugation_CapEqQdet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option synthInstance.maxHeartbeats 200000

theorem PositivityTheory.NCmp.cap_eq_qdet {E : Type} [Field E] [NumberField E] [NumberField.IsTotallyComplex E] (a : ℕ)
    (τ : E →+* ℂ) (u : ℂ) :
    (GlobalTheory.CuspRep.cap (a := a) τ u : Module.End ℂ (GlobalTheory.CuspRep.Sm E a)) =
      Formalism.REAL.qdet (GlobalTheory.CuspRep.Eop (a := a) τ) (u + ((a : ℂ) - 1) / 2) := by sorry
