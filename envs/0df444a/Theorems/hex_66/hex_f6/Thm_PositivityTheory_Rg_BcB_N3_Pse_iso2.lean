-- Prove2me | Theorems.hex_66.hex_f6.Thm_PositivityTheory_Rg_BcB_N3_Pse_iso2
-- name    : PositivityTheory.Rg.BcB.N3.Pse.iso2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T00:57:48.75291+00:00
-- url     : https://prove2.me/theorems/66f6ee81-cbc4-59a1-a182-9091e6a12d44
-- title:
--   Pse: iso2
-- statement:
--   The Pse construction uses the iso2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/SphericalEmbeddings/NoLinkRev.lean#L70-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/SphericalEmbeddings/NoLinkRev.lean#L70-L84

import Definitions.hex_e8.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_StageLift
import Definitions.hex_af.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_ValuationDetKO
import Definitions.hex_9d.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_IsSmoothCharUnr
import Definitions.hex_c6.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSatakeParameterOfIsSubquotientOfInjective
import Definitions.hex_d7.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalPairIrreducibleUnlinked
import Definitions.hex_55.hex_5d.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnitaryDualGLOfTwo
import Definitions.hex_9e.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialOfIsSubquotient
import Definitions.hex_04.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PrincipalSeriesSubquotientOfCharacters
import Definitions.hex_94.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSubquotientUnramPrinSeriesOfHasSupport
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_6a.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_NoLinkRev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.TypeTwo GlobalTheory.ThetaGL GlobalTheory.LocGL ValuativeRel MeasureTheory
open GlobalTheory.TypeTwo.PowIrrProof
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.N3 PositivityTheory.Rg.BcB.N3.Pse
open PositivityTheory.Rg.BcB.N3
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.Rg.BcB.N3.Pse.iso2 (a b : ℂˣ) (hI1 : (iP (k := k) ![a, b]).IsIrreducible) (hI2 : (iP (k := k) ![b, a]).IsIrreducible) :
    Nonempty ((iP (k := k) ![a, b]).Equiv (iP (k := k) ![b, a])) := by sorry
