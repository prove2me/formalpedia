-- Prove2me | Theorems.hex_7b.hex_8d.Thm_P2M_PositivityTheory_Pf1_SegRepC_SegTwo_isSmooth_segTerm__e3d58506f743
-- name    : P2M_PositivityTheory_Pf1_SegRepC_SegTwo_isSmooth_segTerm__e3d58506f743
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T19:10:07.230533+00:00
-- url     : https://prove2.me/theorems/7b8dba7f-f273-5b73-96db-4bddcfd3b4c5
-- title:
--   P2 M Positivity Theory Pf1 Seg Rep C Seg Two is Smooth seg Term  e3d58506f743: P2 M Positivity Theory Pf1 Seg Rep C Seg Two is Smooth seg Term  e3d58506f743
-- statement:
--   The P2 M Positivity Theory Pf1 Seg Rep C Seg Two is Smooth seg Term  e3d58506f743 construction uses the P2 M Positivity Theory Pf1 Seg Rep C Seg Two is Smooth seg Term  e3d58506f743 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/SegmentJacquetSubquotients/HasFiniteLengthJacSub.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/SegmentJacquetSubquotients/HasFiniteLengthJacSub.lean#L28-L30

import Mathlib
import Definitions.hex_59.hex_2f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_SegTwo
import Definitions.hex_b2.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EquivOfMultiplicityOneUniqueFactor
import Definitions.hex_53.hex_5d.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SegmentRepresentations_IsIrreduciblePiTensorSegTerm
import Definitions.hex_43.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SocleOfMultiplicityOne
import Definitions.hex_e4.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIrrRepInjective
import Definitions.hex_d4.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetQuotientEigenvector
import Definitions.hex_90.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityPosOfSocle
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_6b.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_HasFiniteLengthJacSub
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.JHMult GlobalTheory.Published GlobalTheory.SegmentRepModel
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.SegRepC PositivityTheory.Pf1.SegRepC.SegTwo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_PositivityTheory_Pf1_SegRepC_SegTwo_isSmooth_segTerm__e3d58506f743 {d l : ℕ} (σ : IrrRep (GL (Fin d) k)) (a : Fin l) :
    IsSmooth (segTerm σ.ρ l a) := by sorry

alias «PositivityTheory».«Pf1».«SegRepC».«SegTwo».«isSmooth_segTerm'» := P2M_PositivityTheory_Pf1_SegRepC_SegTwo_isSmooth_segTerm__e3d58506f743
