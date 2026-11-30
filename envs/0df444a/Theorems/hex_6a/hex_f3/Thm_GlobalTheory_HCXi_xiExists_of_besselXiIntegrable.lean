-- Prove2me | Theorems.hex_6a.hex_f3.Thm_GlobalTheory_HCXi_xiExists_of_besselXiIntegrable
-- name    : GlobalTheory.HCXi.xiExists_of_besselXiIntegrable
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T07:16:25.741969+00:00
-- url     : https://prove2.me/theorems/6af3fc5d-015e-496c-8ec5-84db502839aa
-- title:
--   HCXi: xi Exists of bessel Xi Integrable
-- statement:
--   The HCXi construction uses the xi Exists of bessel Xi Integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/XiExistsOfBesselXiIntegrable.lean#L9-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/XiExistsOfBesselXiIntegrable.lean#L9-L9

import Mathlib
import Definitions.hex_d9.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_BesselIntegrals_BesselXiIntegrable
import Definitions.hex_3e.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_SphericalFunctionFunctionalEq
import Definitions.hex_fa.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_SphericalFunctionLeOne
import Definitions.hex_e8.hex_08.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingExistence
import Definitions.hex_ed.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_XiExistsOfBesselXiIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HCXi

theorem GlobalTheory.HCXi.xiExists_of_besselXiIntegrable : BesselXiIntegrable → Formalism.FourierDecayAlt.B.XiExists := by sorry
