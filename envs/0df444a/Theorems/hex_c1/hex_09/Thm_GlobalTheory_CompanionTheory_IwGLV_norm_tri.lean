-- Prove2me | Theorems.hex_c1.hex_09.Thm_GlobalTheory_CompanionTheory_IwGLV_norm_tri
-- name    : GlobalTheory.CompanionTheory.IwGLV.norm_tri
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:03:34.784459+00:00
-- url     : https://prove2.me/theorems/c109085a-7f37-5f5e-9f35-2a32b86d6e87
-- title:
--   Iw GLV: norm tri
-- statement:
--   The Iw GLV construction uses the norm tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriGlValuedDatum.lean#L475-L480
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriGlValuedDatum.lean#L475-L480

import Mathlib
import Definitions.hex_17.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_CasselmanStrictlyDominantExample
import Definitions.hex_d5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdInvOfBlockTriangular
import Definitions.hex_0f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlValuedDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct GlobalTheory.IwahoriFactor
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwGLV
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}

theorem GlobalTheory.CompanionTheory.IwGLV.norm_tri {α : Type} [LinearOrder α] {b : Fin n → α} (hb : Function.Injective b)
    {t : GL (Fin n) L} (ht : t ∈ btSub b) :
    t ∈ Subgroup.normalizer ((triSub b hb : Subgroup (GL (Fin n) L)) : Set (GL (Fin n) L)) := by sorry
