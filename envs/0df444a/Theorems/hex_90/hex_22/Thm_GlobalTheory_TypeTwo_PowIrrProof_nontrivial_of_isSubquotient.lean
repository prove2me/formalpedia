-- Prove2me | Theorems.hex_90.hex_22.Thm_GlobalTheory_TypeTwo_PowIrrProof_nontrivial_of_isSubquotient
-- name    : GlobalTheory.TypeTwo.PowIrrProof.nontrivial_of_isSubquotient
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T00:46:07.545386+00:00
-- url     : https://prove2.me/theorems/9022d4a3-d884-5737-8b1f-fb497f9b35a5
-- title:
--   Pow Irr Proof: nontrivial of is Subquotient
-- statement:
--   The Pow Irr Proof construction uses the nontrivial of is Subquotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NontrivialOfIsSubquotient.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NontrivialOfIsSubquotient.lean#L40-L45

import Mathlib
import Definitions.hex_bb.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneSubOfIsIrreducible
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_55.hex_5d.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnitaryDualGLOfTwo
import Definitions.hex_04.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PrincipalSeriesSubquotientOfCharacters
import Definitions.hex_94.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSubquotientUnramPrinSeriesOfHasSupport
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
import Definitions.hex_9e.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialOfIsSubquotient
import Theorems.hex_e0.hex_35.Thm_GlobalTheory_CompanionTheory_CoarseOcc_nontrivial_of_isSubquotient

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.TypeTwo GlobalTheory.ThetaGL GlobalTheory.LocGL
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TypeTwo GlobalTheory.TypeTwo.PowIrrProof
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.TypeTwo.PowIrrProof.nontrivial_of_isSubquotient {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] {σ : Representation ℂ G W} {ρ : Representation ℂ G V} (h : IsSubquotient σ ρ) [Nontrivial W] :
    Nontrivial V := by sorry
