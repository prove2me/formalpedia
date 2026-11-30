-- Prove2me | Theorems.hex_d7.hex_b5.Thm_PI_AprimeInfG_exp_embed
-- name    : PI.AprimeInfG.exp_embed
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T10:34:50.929666+00:00
-- url     : https://prove2.me/theorems/d7b5e22c-cb07-4a13-9648-3ae7ca743b3d
-- title:
--   Aprime Inf G: exp embed
-- statement:
--   The Aprime Inf G construction uses the exp embed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/BlockEmb.lean#L96-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/BlockEmb.lean#L96-L112

import Mathlib
import Definitions.hex_57.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_BlockEmb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfG
open scoped Matrix
variable {n k : ℕ} {S : Finset (Fin n)}
set_option backward.isDefEq.respectTransparency false

theorem PI.AprimeInfG.exp_embed (e : Fin k ≃ S) (X : Matrix (Fin k) (Fin k) ℂ) :
    NormedSpace.exp (emb0 e X) = emb0 e (NormedSpace.exp X) + (1 - emb0 e 1) := by sorry
