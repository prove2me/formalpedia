-- Prove2me | Theorems.hex_58.hex_86.Thm_PositivityTheory_RgJS_BetaGeneratingBounds_entry_lim
-- name    : PositivityTheory.RgJS.BetaGeneratingBounds.entry_lim
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:47:04.732154+00:00
-- url     : https://prove2.me/theorems/58866241-dbb2-53f0-a1ff-5f6c1424a174
-- title:
--   Beta Generating Bounds: entry lim
-- statement:
--   The Beta Generating Bounds construction uses the entry lim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/BetaGenerators/BetaGeneratingOfSumBound.lean#L192-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/BetaGenerators/BetaGeneratingOfSumBound.lean#L192-L213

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

theorem PositivityTheory.RgJS.BetaGeneratingBounds.entry_lim (α : Fin m → ℂ) (b : Fin k → ℂ) (X : ℂ) (i c : Fin k) {H : ℂ}
    (hH : HasSum (fun p => hN p α * (b i * X) ^ p) H) :
    Tendsto (fun L => ML α b X L i c) atTop (𝓝 (H * b i ^ stair k c)) := by sorry
