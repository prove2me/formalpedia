-- Prove2me | Theorems.hex_4b.hex_0e.Thm_GlobalTheory_IdemIsotropic_hform_mulVec
-- name    : GlobalTheory.IdemIsotropic.hform_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T21:09:14.626963+00:00
-- url     : https://prove2.me/theorems/4b0e40b4-67c6-5f3c-98ad-bc8151a7ca4c
-- title:
--   Idem Isotropic: hform mul Vec
-- statement:
--   The Idem Isotropic construction uses the hform mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicIdempotentGivesDualStableSubspaces.lean#L36-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicIdempotentGivesDualStableSubspaces.lean#L36-L43

import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_b6.hex_0a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ParabolicLeviDecomposition
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_17.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticTraceFromModelStatement
import Definitions.hex_c0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmDataIsCMExtAndGramIsHermND
import Definitions.hex_6a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicIdempotentGivesDualStableSubspaces
import Theorems.hex_43.hex_28.Thm_Formalism_UG_P_hform_mulVec
import Theorems.hex_1d.hex_e1.Thm_GlobalTheory_ClassParam_hform_mulVec
import Theorems.hex_67.hex_42.Thm_GlobalTheory_InertIwasawa_hform_mulVec
import Theorems.hex_1a.hex_24.Thm_GlobalTheory_LFun_InertChart_hform_mulVec
import Theorems.hex_38.hex_87.Thm_GlobalTheory_Mem_ClassFinite_hform_mulVec
import Theorems.hex_81.hex_01.Thm_GlobalTheory_Member_RatElt_hform_mulVec
import Theorems.hex_fb.hex_92.Thm_GlobalTheory_UnitVectorStabEq_hform_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.TruncKer GlobalTheory.IndefiniteRowSideFullHecke.NonFieldTypeVanishingAlt GlobalTheory.Chamber GlobalTheory.Cusp
open scoped TensorProduct
open GlobalTheory GlobalTheory.IdemIsotropic
open Matrix Formalism.UG
variable {D : D7}

theorem GlobalTheory.IdemIsotropic.hform_mulVec {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] (σ : A →+* A)
    (J M N : Matrix n n A) (a b : n → A) :
    hform σ J (M *ᵥ a) (N *ᵥ b) = hform σ (cT σ M * J * N) a b := by sorry
