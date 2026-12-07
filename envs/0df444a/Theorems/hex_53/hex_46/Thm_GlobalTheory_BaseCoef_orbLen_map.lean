-- Prove2me | Theorems.hex_53.hex_46.Thm_GlobalTheory_BaseCoef_orbLen_map
-- name    : GlobalTheory.BaseCoef.orbLen_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:19:23.021579+00:00
-- url     : https://prove2.me/theorems/5346a8bb-15be-5e0d-9d60-057c330d2299
-- title:
--   Base Coef: orb Len map
-- statement:
--   The Base Coef construction uses the orb Len map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CharacterSetMapCoefficientFieldProperties.lean#L21-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CharacterSetMapCoefficientFieldProperties.lean#L21-L43

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_49.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InclIntegral
import Definitions.hex_83.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterSetMapCoefficientFieldProperties
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
open GlobalTheory.BaseCoef
open GlobalTheory GlobalTheory.BaseCoef

theorem GlobalTheory.BaseCoef.orbLen_map {G LL LL' : Type} [Group G] [Field LL] [Field LL'] (f : LL →+* LL')
    (I : Subgroup G) (Fr : G) (a b : I →* LLˣ) :
    Formalism.MainNotions.ElementDenominator.orbLen I Fr ((Units.map (f : LL →* LL')).comp a * ((Units.map (f : LL →* LL')).comp b)⁻¹) =
      Formalism.MainNotions.ElementDenominator.orbLen I Fr (a * b⁻¹) := by sorry
