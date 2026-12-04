-- Prove2me | Theorems.hex_60.hex_06.Thm_PositivityTheory_RgJS_RigidityLemmas_unrAt_inv
-- name    : PositivityTheory.RgJS.RigidityLemmas.unrAt_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:03:12.721599+00:00
-- url     : https://prove2.me/theorems/6006431b-2c90-595f-966d-89ce4e6c982d
-- title:
--   Rigidity Lemmas: unr At inv
-- statement:
--   The Rigidity Lemmas construction uses the unr At inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/RigidityCriterion/JacquetShalikaRigidityOfBound.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/RigidityCriterion/JacquetShalikaRigidityOfBound.lean#L17-L19

import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_cf.hex_c4.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_RigidityCriterion_JacquetShalikaRigidityOfBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep
open scoped ComplexConjugate
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.RigidityLemmas
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
omit [IsTotallyComplex E]

theorem PositivityTheory.RgJS.RigidityLemmas.unrAt_inv {χ : HChar E} {w : HeightOneSpectrum (𝓞 E)} (h : χ.UnrAt w) : (χ⁻¹).UnrAt w := by sorry
