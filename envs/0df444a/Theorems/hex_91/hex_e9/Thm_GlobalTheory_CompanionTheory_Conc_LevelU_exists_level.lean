-- Prove2me | Theorems.hex_91.hex_e9.Thm_GlobalTheory_CompanionTheory_Conc_LevelU_exists_level
-- name    : GlobalTheory.CompanionTheory.Conc.LevelU.exists_level
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:53:30.920161+00:00
-- url     : https://prove2.me/theorems/91e9b205-0b4b-58fb-866c-940f8d29652d
-- title:
--   Level U: exists level
-- statement:
--   The Level U construction uses the exists level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsOpenIntegralSubgroup.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsOpenIntegralSubgroup.lean#L12-L18

import Mathlib
import Definitions.hex_27.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_AllLeaves
import Definitions.hex_d5.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UfamConst
import Definitions.hex_d1.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOpenLevel
import Definitions.hex_6d.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOpenIntegralSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ENNReal
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Polynomial
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs GlobalTheory.CompanionTheory.Conc
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Conc GlobalTheory.CompanionTheory.Conc.LevelU

theorem GlobalTheory.CompanionTheory.Conc.LevelU.exists_level : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (N : ℕ) (L : Subgroup (GL (Fin N) (Af E))), IsOpen (L : Set (GL (Fin N) (Af E))) →
  ∃ U : Subgroup (AdelicGLn.integralFiniteGL E N), IsOpen (U : Set (AdelicGLn.integralFiniteGL E N)) ∧ ∀ u : U, ∃ k ∈ L,
    finEmb E N ((u : AdelicGLn.integralFiniteGL E N) : AdelicGLn.FiniteAdelicGL E N) = finGL E N k := by sorry
