-- Prove2me | Theorems.hex_4c.hex_5c.Thm_UpperTheory_ConvolutionTheory_Sph_unlinked
-- name    : UpperTheory.ConvolutionTheory.Sph.unlinked
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T02:47:24.42455+00:00
-- url     : https://prove2.me/theorems/4c5c9ec3-7483-5747-82ae-aacb5e1f549e
-- title:
--   Sph: unlinked
-- statement:
--   The Sph construction uses the unlinked property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalIdeles/Unlinked.lean#L9-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalIdeles/Unlinked.lean#L9-L40

import Mathlib
import Definitions.hex_b4.hex_6d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalIdeles_RamDefs
import Definitions.hex_c4.hex_cc.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_JacquetShalikaBound
import Definitions.hex_43.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_AbsoluteCharacterNorms_UnitExponentHolds
import Definitions.hex_f4.hex_24.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_SatakeTwists_SatakeTwistHolds
import Definitions.hex_44.hex_c2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalIdeles_Unlinked
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep UpperTheory.CBC

theorem UpperTheory.ConvolutionTheory.Sph.unlinked :
    UpperTheory.ConvolutionTheory.Sph.Unlinked := by sorry
