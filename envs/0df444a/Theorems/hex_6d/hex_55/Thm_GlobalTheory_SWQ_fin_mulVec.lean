-- Prove2me | Theorems.hex_6d.hex_55.Thm_GlobalTheory_SWQ_fin_mulVec
-- name    : GlobalTheory.SWQ.fin_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:45:01.692281+00:00
-- url     : https://prove2.me/theorems/6d55fe29-112d-5447-8595-6e7d2c7ec117
-- title:
--   SWQ: fin mul Vec
-- statement:
--   The SWQ construction uses the fin mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ContinuousBdGen.lean#L160-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ContinuousBdGen.lean#L160-L163

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_8b.hex_82.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousBdGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.SWQ

theorem GlobalTheory.SWQ.fin_mulVec {F : Type} [Field F] [NumberField F] {N : ℕ} (M : Matrix (Fin N) (Fin N) (AF F))
    (v : Fin N → AF F) : fin (M.mulVec v) = (M.map (sndA F).toRingHom).mulVec (fin v) := by sorry
