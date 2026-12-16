-- Prove2me | Theorems.hex_4b.hex_4e.Thm_GlobalTheory_T_localisation_inverseHalfDifferent_eq_one_unramified
-- name    : GlobalTheory.T.localisation_inverseHalfDifferent_eq_one_unramified
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T17:33:45.926578+00:00
-- url     : https://prove2.me/theorems/4b4e3274-d04a-5cf7-97a9-0c0ec1a3dab9
-- title:
--   T: localisation inverse Half Different eq one unramified
-- statement:
--   The T construction uses the localisation inverse Half Different eq one unramified property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalisationInverseHalfDifferentEqOneUnramifiedStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalisationInverseHalfDifferentEqOneUnramifiedStatement.lean#L9-L10

import Mathlib
import Definitions.hex_85.hex_03.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalisationInverseHalfDifferentEqOneUnramified
import Definitions.hex_31.hex_31.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SameOffRefl
import Definitions.hex_1e.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOne
import Definitions.hex_3e.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ToLEInvApply
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Definitions.hex_27.hex_00.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalisationInverseHalfDifferentEqOneUnramifiedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG Formalism.L2.DIV Formalism.L2.G.Pend Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat GlobalTheory.TwV GlobalTheory.TwV.Xc TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.localisation_inverseHalfDifferent_eq_one_unramified : ∀ (D : D7) (p : ℕ), p.Prime → ∀ P : HeightOneSpectrum (𝓞 D.host.E), ((p : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal → ((p : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal ^ 2 → Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (D.host.AA0 : Submodule (𝓞 D.host.E) D.host.E) = Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (1 : Submodule (𝓞 D.host.E) D.host.E) := by sorry
