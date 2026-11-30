-- Prove2me | Theorems.hex_6f.hex_26.Thm_GlobalTheory_FinTrace_dcToOrbit_bijective
-- name    : GlobalTheory.FinTrace.dcToOrbit_bijective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:46:32.953556+00:00
-- url     : https://prove2.me/theorems/6f26d1a0-f0aa-44cd-9b5f-0badd9309b95
-- title:
--   Fin Trace: dc To Orbit bijective
-- statement:
--   The Fin Trace construction uses the dc To Orbit bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantsMonomialApproximation.lean#L23-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantsMonomialApproximation.lean#L23-L40

import Mathlib
import Definitions.hex_5b.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerEquivLocPart
import Definitions.hex_66.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantsMonomialApproximation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open GlobalTheory GlobalTheory.FinTrace

theorem GlobalTheory.FinTrace.dcToOrbit_bijective (G : Type) [Group G] (H K : Subgroup G) :
    Function.Bijective (dcToOrbit G H K) := by sorry
