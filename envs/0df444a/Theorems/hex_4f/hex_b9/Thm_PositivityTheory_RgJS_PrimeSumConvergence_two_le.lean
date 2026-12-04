-- Prove2me | Theorems.hex_4f.hex_b9.Thm_PositivityTheory_RgJS_PrimeSumConvergence_two_le
-- name    : PositivityTheory.RgJS.PrimeSumConvergence.two_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:02:14.006056+00:00
-- url     : https://prove2.me/theorems/4fb91690-c50f-5db2-9368-e5edfc29d2cf
-- title:
--   Prime Sum Convergence: two le
-- statement:
--   The Prime Sum Convergence construction uses the two le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/PrimeNonSummability/PrimeSumConvergesAndDiverges.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/PrimeNonSummability/PrimeSumConvergesAndDiverges.lean#L12-L13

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

theorem PositivityTheory.RgJS.PrimeSumConvergence.two_le (S : Finset (HeightOneSpectrum (𝓞 E))) (w : Off E S) : 2 ≤ nq w := by sorry
