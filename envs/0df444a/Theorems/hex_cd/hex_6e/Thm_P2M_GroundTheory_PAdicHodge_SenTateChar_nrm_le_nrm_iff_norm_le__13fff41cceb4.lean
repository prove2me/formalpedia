-- Prove2me | Theorems.hex_cd.hex_6e.Thm_P2M_GroundTheory_PAdicHodge_SenTateChar_nrm_le_nrm_iff_norm_le__13fff41cceb4
-- name    : P2M_GroundTheory_PAdicHodge_SenTateChar_nrm_le_nrm_iff_norm_le__13fff41cceb4
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:45:51.797482+00:00
-- url     : https://prove2.me/theorems/cd6ee99c-baf5-50b9-a9c1-4c1b69df90d6
-- title:
--   P2 M Ground Theory PAdic Hodge Sen Tate Char nrm le nrm iff norm le  13fff41cceb4: P2 M Ground Theory PAdic Hodge Sen Tate Char nrm le nrm iff norm le  13fff41cceb4
-- statement:
--   The P2 M Ground Theory PAdic Hodge Sen Tate Char nrm le nrm iff norm le  13fff41cceb4 construction uses the P2 M Ground Theory PAdic Hodge Sen Tate Char nrm le nrm iff norm le  13fff41cceb4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharTrace.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharTrace.lean#L24-L25

import Mathlib
import Definitions.hex_fe.hex_77.Def_GroundTheory_PAdicHodge_SenTateCharLevels
import Definitions.hex_6c.hex_f8.Def_GroundTheory_PAdicHodge_SenTateCharStep
import Definitions.hex_52.hex_3c.Def_GroundTheory_PAdicHodge_SenTateCharClosure
import Definitions.hex_ad.hex_a5.Def_GroundTheory_PAdicHodge_SenTateCharTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.SenTateChar
open CyclNorms GroundTheory.LocalField ValuativeRel
variable {p : ℕ} [hp : Fact p.Prime]
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {η : Gal(PadicAlgCl p/K) →* ℤ_[p]ˣ}

theorem P2M_GroundTheory_PAdicHodge_SenTateChar_nrm_le_nrm_iff_norm_le__13fff41cceb4 (x y : PadicAlgCl p) : nrm K x ≤ nrm K y ↔ ‖x‖ ≤ ‖y‖ := by sorry

alias «GroundTheory».«PAdicHodge».«SenTateChar».«nrm_le_nrm_iff_norm_le'» := P2M_GroundTheory_PAdicHodge_SenTateChar_nrm_le_nrm_iff_norm_le__13fff41cceb4
