-- Prove2me | Theorems.hex_7f.hex_8e.Thm_GlobalTheory_OSplitCore_mem_mul_of_mem
-- name    : GlobalTheory.OSplitCore.mem_mul_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:21:18.296105+00:00
-- url     : https://prove2.me/theorems/7f8e0a56-1b7d-57a0-988f-5ff3afec4023
-- title:
--   OSplit Core: mem mul of mem
-- statement:
--   The OSplit Core construction uses the mem mul of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFiniteSplittingSetFrobeniusPolynomials.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFiniteSplittingSetFrobeniusPolynomials.lean#L22-L27

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SplitRep
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_ba.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SemisimpleMatrixRepIsInternalIrreducible
import Definitions.hex_b3.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceNondegenerateOfIsSSRep
import Definitions.hex_f9.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsIrrSubOfIsIrrSubMapStatement
import Definitions.hex_bd.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MatrixSystemNonzeroSolutionDescendsStatement
import Definitions.hex_e0.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAbsolutelyIrreducibleSplitRepOfConstituentModeStatement
import Definitions.hex_b4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConstituentImageStatement
import Definitions.hex_a8.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLeftInverseRestrictStableSubmoduleMatrixReStatement
import Definitions.hex_a7.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousRingHomFiniteDvrToPadicAlgClosureStatement
import Definitions.hex_b9.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyEqOfEqOnDenseStatement
import Definitions.hex_1c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftRepOfEntriesInImageStatement
import Definitions.hex_40.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImageFiniteMemSubringStatement
import Definitions.hex_9d.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteSplittingSetFrobeniusPolynomials
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.OSplitCore

theorem GlobalTheory.OSplitCore.mem_mul_of_mem {A : Type} [CommRing A] (R : Subring A) {m n q : ℕ} (X : Matrix (Fin m) (Fin n) A)
    (Y : Matrix (Fin n) (Fin q) A) (hX : ∀ i j, X i j ∈ R) (hY : ∀ i j, Y i j ∈ R) :
    ∀ i j, (X * Y) i j ∈ R := by sorry
