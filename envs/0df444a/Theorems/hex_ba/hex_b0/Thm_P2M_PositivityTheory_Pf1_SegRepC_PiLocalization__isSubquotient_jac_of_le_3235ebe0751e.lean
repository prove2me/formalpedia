-- Prove2me | Theorems.hex_ba.hex_b0.Thm_P2M_PositivityTheory_Pf1_SegRepC_PiLocalization__isSubquotient_jac_of_le_3235ebe0751e
-- name    : P2M_PositivityTheory_Pf1_SegRepC_PiLocalization__isSubquotient_jac_of_le_3235ebe0751e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T19:10:15.482867+00:00
-- url     : https://prove2.me/theorems/bab0268b-f638-5f0c-af28-31b2e9f4366e
-- title:
--   P2 M Positivity Theory Pf1 Seg Rep C Pi Localization  is Subquotient jac of le 3235ebe0751e: P2 M Positivity Theory Pf1 Seg Rep C Pi Localization  is Subquotient jac of le 3235ebe0751e
-- statement:
--   The P2 M Positivity Theory Pf1 Seg Rep C Pi Localization  is Subquotient jac of le 3235ebe0751e construction uses the P2 M Positivity Theory Pf1 Seg Rep C Pi Localization  is Subquotient jac of le 3235ebe0751e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/SegmentJacquetSubquotients/IsSubquotientJacOfLe.lean#L36-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/SegmentJacquetSubquotients/IsSubquotientJacOfLe.lean#L36-L43

import Mathlib
import Definitions.hex_59.hex_2f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_SegTwo
import Definitions.hex_b2.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EquivOfMultiplicityOneUniqueFactor
import Definitions.hex_d4.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetQuotientEigenvector
import Definitions.hex_97.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_JacquetModuleFiniteLength
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_53.hex_5d.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SegmentRepresentations_IsIrreduciblePiTensorSegTerm
import Definitions.hex_43.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SocleOfMultiplicityOne
import Definitions.hex_a5.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_IsSubquotientJacOfLe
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
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.SegRepC PositivityTheory.Pf1.SegRepC.PiLocalization₂
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
set_option synthInstance.maxHeartbeats 400000

theorem P2M_PositivityTheory_Pf1_SegRepC_PiLocalization__isSubquotient_jac_of_le_3235ebe0751e {d l : ℕ} (σ : IrrRep (GL (Fin d) k))
    {S T : Subrepresentation (multiProd (consecBlocks l d) (segTerm σ.ρ l))} (hST : S.toSubmodule ≤ T.toSubmodule)
    {X : Type} [AddCommGroup X] [Module ℂ X] {π : Representation ℂ (Levi k fun _ : Fin l => Fin d) X}
    (h : IsSubquotient π (jac (consecBlocks l d) S.toRepresentation)) :
    IsSubquotient π (jac (consecBlocks l d) T.toRepresentation) := by sorry

alias «PositivityTheory».«Pf1».«SegRepC».«PiLocalization₂».«isSubquotient_jac_of_le» := P2M_PositivityTheory_Pf1_SegRepC_PiLocalization__isSubquotient_jac_of_le_3235ebe0751e
