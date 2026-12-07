-- Prove2me | Theorems.hex_5e.hex_3e.Thm_PositivityTheory_RgJS_LocalDeterminantOne_locGL_sc
-- name    : PositivityTheory.RgJS.LocalDeterminantOne.locGL_sc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:34:58.804587+00:00
-- url     : https://prove2.me/theorems/5e3e10a1-8c55-5e84-be6d-80a9a4cb50cd
-- title:
--   Local Determinant One: loc GL sc
-- statement:
--   The Local Determinant One construction uses the loc GL sc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/DeterminantOneCharacters/DeterminantOneConditionHolds.lean#L16-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/DeterminantOneCharacters/DeterminantOneConditionHolds.lean#L16-L30

import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_7f.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_SphericalVectorMemFixedRight
import Definitions.hex_7f.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_DeterminantOneCharacters_DeterminantOneConditionHolds
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.LocalDeterminantOne
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem PositivityTheory.RgJS.LocalDeterminantOne.locGL_sc (a : ℕ) (w : HeightOneSpectrum (𝓞 E)) {ϖ : w.adicCompletion E} (h0 : ϖ ≠ 0) :
    locGL E a w (GlobalTheory.CompanionTheory.Ipf.Val.SphM.sc w a h0) =
      Matrix.GeneralLinearGroup.scalar (Fin a) (locU w (Units.mk0 ϖ h0)) := by sorry
