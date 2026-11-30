-- Prove2me | Theorems.hex_6f.hex_0b.Thm_Formalism_L2_Th1_F_S2IsogenyPsi_isPreconnected_dom
-- name    : Formalism.L2.Th1.F.S2IsogenyPsi.isPreconnected_dom
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T08:55:45.083089+00:00
-- url     : https://prove2.me/theorems/6f0b4c2e-a98c-4619-826c-9438898d73c8
-- title:
--   S2 Isogeny Psi: is Preconnected dom
-- statement:
--   The S2 Isogeny Psi construction uses the is Preconnected dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/EisensteinTranslationProducts/AnalyticIdentityTheorems/QuasiPeriodConstIsogeny.lean#L16-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/EisensteinTranslationProducts/AnalyticIdentityTheorems/QuasiPeriodConstIsogeny.lean#L16-L35

import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_44.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_QuasiPeriodConstIsogeny
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F
open Formalism.L2.Th1.F.S2IsogenyPsi

theorem Formalism.L2.Th1.F.S2IsogenyPsi.isPreconnected_dom (L : PeriodPair) (α : ℂ) (hα : α ≠ 0) : IsPreconnected (dom L α) := by sorry
