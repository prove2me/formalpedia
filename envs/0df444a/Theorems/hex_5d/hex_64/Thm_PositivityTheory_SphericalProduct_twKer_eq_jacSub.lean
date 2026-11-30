-- Prove2me | Theorems.hex_5d.hex_64.Thm_PositivityTheory_SphericalProduct_twKer_eq_jacSub
-- name    : PositivityTheory.SphericalProduct.twKer_eq_jacSub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:02:03.886093+00:00
-- url     : https://prove2.me/theorems/5d64927f-a221-5e93-b5e7-7fcf7eda8be3
-- title:
--   Spherical Product: tw Ker eq jac Sub
-- statement:
--   The Spherical Product construction uses the tw Ker eq jac Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/StrictDominance/JointGeneralisedEigenvectors/CasselmanStrictlyDominantExample.lean#L42-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/StrictDominance/JointGeneralisedEigenvectors/CasselmanStrictlyDominantExample.lean#L42-L53

import Definitions.hex_f3.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_IsJointGenEig
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_44.hex_d5.Def_Formalism_SatakeDualWeyl_StatementF
import Definitions.hex_a7.hex_10.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_IsStrictDom
import Definitions.hex_17.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_CasselmanStrictlyDominantExample
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG
open PositivityTheory PositivityTheory.SphericalProduct

theorem PositivityTheory.SphericalProduct.twKer_eq_jacSub {G : Type} [Group G] [TopologicalSpace G] (D : CassData G) (P : G → Prop)
    (hP : ∀ g, g ∈ D.N ↔ P g) {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) :
    twKer ρ D.N 1 = jacSub ρ P := by sorry
