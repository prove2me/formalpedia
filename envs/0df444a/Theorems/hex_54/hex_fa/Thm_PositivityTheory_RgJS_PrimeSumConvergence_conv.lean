-- Prove2me | Theorems.hex_54.hex_fa.Thm_PositivityTheory_RgJS_PrimeSumConvergence_conv
-- name    : PositivityTheory.RgJS.PrimeSumConvergence.conv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:02:32.524896+00:00
-- url     : https://prove2.me/theorems/54fa6ce4-fd86-5aea-8221-cf8a6b9d29cd
-- title:
--   Prime Sum Convergence: conv
-- statement:
--   The Prime Sum Convergence construction uses the conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/PrimeNonSummability/PrimeSumConvergesAndDiverges.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/PrimeNonSummability/PrimeSumConvergesAndDiverges.lean#L15-L17

import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_39.hex_01.Def_GroundTheory_GlobalFields_TateThesis_PrimeZetaPole
import Definitions.hex_96.hex_b0.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_PrimeNonSummability_PrimeSumConvergesAndDiverges
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open PositivityTheory PositivityTheory.RgJS PositivityTheory.RgJS.PrimeSumConvergence
variable {E : Type} [Field E] [NumberField E]

theorem PositivityTheory.RgJS.PrimeSumConvergence.conv (S : Finset (HeightOneSpectrum (𝓞 E))) (σ : ℝ) (hσ : 1 < σ) :
    Summable fun w : Off E S => (nq w : ℝ) ^ (-σ) := by sorry
