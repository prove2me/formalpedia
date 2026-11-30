-- Prove2me | Theorems.hex_4c.hex_d4.Thm_GlobalTheory_CompanionTheory_JacSph_hecke_pow
-- name    : GlobalTheory.CompanionTheory.JacSph.hecke_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:36:27.302033+00:00
-- url     : https://prove2.me/theorems/4cd41877-5397-54d0-ae2b-9f46e114e116
-- title:
--   Jac Sph: hecke pow
-- statement:
--   The Jac Sph construction uses the hecke pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryJacquetNonzero.lean#L19-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryJacquetNonzero.lean#L19-L31

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_17.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_CasselmanStrictlyDominantExample
import Definitions.hex_a4.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabFiniteIndexOfSmooth
import Definitions.hex_c5.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsStrictDom
import Definitions.hex_f6.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormHeckeVecDosetInd
import Definitions.hex_0b.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SatakePowerNonvanishingStatement
import Definitions.hex_d9.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NilpotentOfProjectionZero
import Definitions.hex_f1.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsDomMonoid
import Definitions.hex_12.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasselmanFirstPropertyStatement
import Definitions.hex_2c.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCharacterExistsUniqueStatement
import Definitions.hex_f6.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriUnipotentDatumStatement
import Definitions.hex_97.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantUnipotentContractionStatement
import Definitions.hex_44.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryJacquetNonzero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JacSph

theorem GlobalTheory.CompanionTheory.JacSph.hecke_pow {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (D : CassData G) {V : Type}
    [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V) (hπ : IsSmooth π) (t : D.T) (ht : D.IsDom t)
    (U : Module.End ℂ (fixed π D.J)) (hU : PositivityTheory.Lbc.IsHeckeOpG π D.J (t : G) U) (r : ℕ) :
    D.IsDom (t ^ r) ∧ PositivityTheory.Lbc.IsHeckeOpG π D.J ((t ^ r : D.T) : G) (U ^ r) := by sorry
