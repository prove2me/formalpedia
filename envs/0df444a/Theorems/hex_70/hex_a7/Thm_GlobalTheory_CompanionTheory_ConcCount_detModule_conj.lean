-- Prove2me | Theorems.hex_70.hex_a7.Thm_GlobalTheory_CompanionTheory_ConcCount_detModule_conj
-- name    : GlobalTheory.CompanionTheory.ConcCount.detModule_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T20:14:53.820713+00:00
-- url     : https://prove2.me/theorems/70a78ae8-df81-5a18-b22d-6c368836be9a
-- title:
--   Conc Count: det Module conj
-- statement:
--   The Conc Count construction uses the det Module conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteLatticePointsSiegel.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteLatticePointsSiegel.lean#L18-L26

import Definitions.hex_27.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_AllLeaves
import Definitions.hex_d5.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UfamConst
import Definitions.hex_9f.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_UnipotentVanishing_InfAtUnipInvEqZero
import Definitions.hex_4c.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_NormalisedExistence_ExistsNormed
import Definitions.hex_1f.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLatticePointsSiegel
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
open GroundTheory.Global GroundTheory.Automorphic.CuspidalSpectrum
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConcCount
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem GlobalTheory.CompanionTheory.ConcCount.detModule_conj (b a c : AdelicGLn.AdelicGL K n) :
    detModule K n (b * a * c * a⁻¹ * b⁻¹) = detModule K n c := by sorry
