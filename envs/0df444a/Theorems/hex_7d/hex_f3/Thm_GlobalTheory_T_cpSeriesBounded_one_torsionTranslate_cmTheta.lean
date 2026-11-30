-- Prove2me | Theorems.hex_7d.hex_f3.Thm_GlobalTheory_T_cpSeriesBounded_one_torsionTranslate_cmTheta
-- name    : GlobalTheory.T.cpSeriesBounded_one_torsionTranslate_cmTheta
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:09:06.480302+00:00
-- url     : https://prove2.me/theorems/7df35595-aa5c-5f45-99ff-b12add55c1cb
-- title:
--   T: cp Series Bounded one torsion Translate cm Theta
-- statement:
--   The T construction uses the cp Series Bounded one torsion Translate cm Theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CpSeriesBoundedOneTorsionTranslateCmThetaStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CpSeriesBoundedOneTorsionTranslateCmThetaStatement.lean#L7-L8

import Mathlib
import Definitions.hex_3c.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesBoundedOneTorsionTranslateCmTheta
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_57.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesBoundedOneTorsionTranslateCmThetaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cpSeriesBounded_one_torsionTranslate_cmTheta : ∀ (d q : ℕ) [Fact q.Prime] (M : Mdl q) (ω : ℂ_[q]) (θ : ℂ → ℂ), d.Prime → d % 16 = 7 → Split d q → IsOK d M.L → M.MChart ω → IsTh d θ → ∀ t : ℂ, PrimeTo d q t → ¬ InOK d (t - 1 / 2) → Bd 1 (hat M.ι (C ω * logS) (U1 d t θ)) := by sorry
