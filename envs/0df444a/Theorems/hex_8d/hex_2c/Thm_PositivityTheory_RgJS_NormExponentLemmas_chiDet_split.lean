-- Prove2me | Theorems.hex_8d.hex_2c.Thm_PositivityTheory_RgJS_NormExponentLemmas_chiDet_split
-- name    : PositivityTheory.RgJS.NormExponentLemmas.chiDet_split
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T00:44:37.376341+00:00
-- url     : https://prove2.me/theorems/8d2c72fb-d9fa-5bd7-a406-c46615968e17
-- title:
--   Norm Exponent Lemmas: chi Det split
-- statement:
--   The Norm Exponent Lemmas construction uses the chi Det split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/DeterminantCharacterSplit/NormExponentEquality.lean#L31-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/DeterminantCharacterSplit/NormExponentEquality.lean#L31-L49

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

theorem PositivityTheory.RgJS.NormExponentLemmas.chiDet_split {a : ℕ} (ha : 0 < a) (c : ℝ) :
    ∃ τ : ℝ, ∀ t : ℝ, ((chiDet a (cpowChar E ((τ : ℂ) * Complex.I)) (splitCentre E a t) : ℂˣ) : ℂ) =
      Complex.exp (c * Complex.I * t) := by sorry
