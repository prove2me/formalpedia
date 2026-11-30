-- Prove2me | Theorems.hex_4b.hex_35.Thm_P2M_PositivityTheory_RgJS_BetaGeneratingBounds_hZ_neg__45e7f232d9a5
-- name    : P2M_PositivityTheory_RgJS_BetaGeneratingBounds_hZ_neg__45e7f232d9a5
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:47:04.799582+00:00
-- url     : https://prove2.me/theorems/4b359f6a-5ff9-58f9-b430-5ef2a98e185c
-- title:
--   P2 M Positivity Theory Rg JS Beta Generating Bounds h Z neg  45e7f232d9a5: P2 M Positivity Theory Rg JS Beta Generating Bounds h Z neg  45e7f232d9a5
-- statement:
--   The P2 M Positivity Theory Rg JS Beta Generating Bounds h Z neg  45e7f232d9a5 construction uses the P2 M Positivity Theory Rg JS Beta Generating Bounds h Z neg  45e7f232d9a5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/BetaGenerators/BetaGeneratingOfSumBound.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/BetaGenerators/BetaGeneratingOfSumBound.lean#L16-L17

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_89.hex_fb.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_StaircaseDeterminants_AlternatingJacobiTrudiOfRelation
import Definitions.hex_6d.hex_f2.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_ProductCoefficients_ElementaryRelationOfGenerating
import Definitions.hex_3a.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_CauchyBinet
import Definitions.hex_89.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_BetaGenerators_BetaGeneratingOfSumBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix Filter Topology GroundTheory.Automorphic GroundTheory.Automorphic.Spherical
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.BetaGeneratingBounds
variable {m k : ℕ}

theorem P2M_PositivityTheory_RgJS_BetaGeneratingBounds_hZ_neg__45e7f232d9a5 (α : Fin m → ℂ) {z : ℤ} (hz : z < 0) : hZ z α = 0 := by sorry

alias «PositivityTheory».«RgJS».«BetaGeneratingBounds».«hZ_neg'» := P2M_PositivityTheory_RgJS_BetaGeneratingBounds_hZ_neg__45e7f232d9a5
