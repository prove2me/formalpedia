-- Prove2me | Theorems.hex_99.hex_19.Thm_Formalism_L2_Th1_E_Ser_unitAt_gaussOne
-- name    : Formalism.L2.Th1.E.Ser.unitAt_gaussOne
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T09:03:04.665217+00:00
-- url     : https://prove2.me/theorems/9919dcfb-e14a-4cc4-812e-c1cd2cb27c79
-- title:
--   Ser: unit At gauss One
-- statement:
--   The Ser construction uses the unit At gauss One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/Series.lean#L154-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/Series.lean#L154-L160

import Definitions.hex_37.hex_9f.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementU
import Definitions.hex_51.hex_4f.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_Series
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries Finset
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.E.Ser
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem Formalism.L2.Th1.E.Ser.unitAt_gaussOne {k : ℕ} {f : K⟦X⟧} (hf : UnitAt k f) : GaussOne f := by sorry
