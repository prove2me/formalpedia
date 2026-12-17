-- Prove2me | Theorems.hex_82.hex_93.Thm_GlobalTheory_CompanionTheory_IwahoriContraction_mem_iwGL_iff
-- name    : GlobalTheory.CompanionTheory.IwahoriContraction.mem_iwGL_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:02:36.633957+00:00
-- url     : https://prove2.me/theorems/829331ff-8f53-5751-8586-1456e337972a
-- title:
--   Iwahori Contraction: mem iw GL iff
-- statement:
--   The Iwahori Contraction construction uses the mem iw GL iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/VLtOneOfOrdLEqOne.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/VLtOneOfOrdLEqOne.lean#L21-L26

import Mathlib
import Definitions.hex_f1.hex_59.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_LocalMatchingOfAssemblyHypotheses
import Definitions.hex_49.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedIwahoriContractionHolds
import Definitions.hex_d8.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriFactorization
import Definitions.hex_29.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriAndMaximalCompactCriteria
import Definitions.hex_8f.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDiagUnit
import Definitions.hex_a8.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VLtOneOfOrdLEqOne
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwahoriContraction
open PositivityTheory.Rg.Bc.ArchbcB.B.M4
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.CompanionTheory.IwahoriContraction.mem_iwGL_iff (w : Pl E) (n : ℕ) (g : GLw n w) :
    g ∈ iwGL n w ↔ g ∈ PositivityTheory.Rg.Tf.Loc.iwahori (m := n) (w.adicCompletion E) := by sorry
