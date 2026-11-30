-- Prove2me | Theorems.hex_ad.hex_b7.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ConjugateMinimaInstance_phiCMinima_loc
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.ConjugateMinimaInstance.phiCMinima_loc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:33:04.923502+00:00
-- url     : https://prove2.me/theorems/adb75507-2e29-4762-8591-95596fb3784b
-- title:
--   Conjugate Minima Instance: phi CMinima loc
-- statement:
--   The Conjugate Minima Instance construction uses the phi CMinima loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/ConjugateMinimaInstance.lean#L98-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/ConjugateMinimaInstance.lean#L98-L106

import Definitions.hex_f3.hex_22.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCSpan
import Definitions.hex_80.hex_58.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinima
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_38.hex_a7.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ConjugateMinimaInstance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1
open Formalism.MainNotions.ModuliIntegralCharts.H1.ConjugateMinimaInstance
open NumberField Formalism.MainNotions.ModuliIntegralCharts Formalism.BasicNotions

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.ConjugateMinimaInstance.phiCMinima_loc (D : D7) {r j p : ℕ} (L : Loc D r j p) {Z : L.Mdl} (y : L.Pt Z) :
    ∃ v : Fin (Module.finrank ℤ (L.Ylat y)) → L.Ylat y, LinearIndependent ℤ v ∧
      ∀ i, L.be y (v i) (v i) / 2 ≤
        (|(NumberField.discr D.host.E : ℝ)| ^ ((2 : ℝ) / Module.finrank ℚ D.host.E)) /
            (2 * Module.finrank ℚ D.host.E) * (Module.finrank ℤ (L.Ylat y) : ℝ) ^ 2 * L.phiCy y := by sorry
