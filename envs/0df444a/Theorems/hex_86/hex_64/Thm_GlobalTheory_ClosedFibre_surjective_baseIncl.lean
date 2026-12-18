-- Prove2me | Theorems.hex_86.hex_64.Thm_GlobalTheory_ClosedFibre_surjective_baseIncl
-- name    : GlobalTheory.ClosedFibre.surjective_baseIncl
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T00:41:16.879342+00:00
-- url     : https://prove2.me/theorems/86643b48-9e5a-570a-a966-ac64b39a1fb9
-- title:
--   Closed Fibre: surjective base Incl
-- statement:
--   The Closed Fibre construction uses the surjective base Incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RatioGenerationModMaxIdealOfClosedFibre.lean#L82-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RatioGenerationModMaxIdealOfClosedFibre.lean#L82-L99

import Mathlib
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_de.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecRatioEqRefl
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_0a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GermRatioAgreeSelf
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Definitions.hex_53.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionAppLESurjectiveAndKer
import Definitions.hex_e3.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatioGenerationModMaxIdealOfClosedFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ClosedFibre
variable (R : Type) [CommRing R] (I : Ideal R)

theorem GlobalTheory.ClosedFibre.surjective_baseIncl (e : ℕ) : Surjective (baseIncl R I e) := by sorry
