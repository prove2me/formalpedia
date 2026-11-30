-- Prove2me | Theorems.hex_8b.hex_f8.Thm_Formalism_L2_Th1_E_UnitPsi2_of
-- name    : Formalism.L2.Th1.E.UnitPsi2_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:59:45.968419+00:00
-- url     : https://prove2.me/theorems/8bf85d67-863d-538c-aaec-3be730522fea
-- title:
--   E: Unit Psi2 of
-- statement:
--   The E construction uses the Unit Psi2 of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/NonsingularNorm.lean#L170-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/NonsingularNorm.lean#L170-L214

import Definitions.hex_37.hex_9f.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementU
import Definitions.hex_4e.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_NonsingularNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open unitAtAlt WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

theorem Formalism.L2.Th1.E.UnitPsi2_of (hN : NonsingNorm) : UnitPsi2 := by sorry
