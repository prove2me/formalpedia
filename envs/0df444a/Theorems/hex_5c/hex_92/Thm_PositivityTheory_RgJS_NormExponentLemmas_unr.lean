-- Prove2me | Theorems.hex_5c.hex_92.Thm_PositivityTheory_RgJS_NormExponentLemmas_unr
-- name    : PositivityTheory.RgJS.NormExponentLemmas.unr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T00:05:23.23321+00:00
-- url     : https://prove2.me/theorems/5c92b44e-cf32-53b0-b9b3-fc33be5ad668
-- title:
--   Norm Exponent Lemmas: unr
-- statement:
--   The Norm Exponent Lemmas construction uses the unr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/DeterminantCharacterSplit/NormExponentEquality.lean#L51-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/DeterminantCharacterSplit/NormExponentEquality.lean#L51-L57

import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_26.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChiDetSplitCentre
import Definitions.hex_d9.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalEqTwistNormalised
import Definitions.hex_e3.hex_0a.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_DeterminantCharacterSplit_NormExponentEquality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.DiscSpec GlobalTheory.UnitaryBC
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele.UnitaryHeckeChar GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CuspQuot GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele GlobalTheory.IdeleCovolume GlobalTheory.CuspRep.Central
open PositivityTheory PositivityTheory.RgJS PositivityTheory.RgJS.NormExponentLemmas
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem PositivityTheory.RgJS.NormExponentLemmas.unr (τ : ℝ) (w : HeightOneSpectrum (𝓞 E)) : (cpowChar E ((τ : ℂ) * Complex.I)).UnrAt w := by sorry
