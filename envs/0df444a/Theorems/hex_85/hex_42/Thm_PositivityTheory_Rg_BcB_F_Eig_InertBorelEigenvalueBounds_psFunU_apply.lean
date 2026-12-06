-- Prove2me | Theorems.hex_85.hex_42.Thm_PositivityTheory_Rg_BcB_F_Eig_InertBorelEigenvalueBounds_psFunU_apply
-- name    : PositivityTheory.Rg.BcB.F.Eig.InertBorelEigenvalueBounds.psFunU_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T23:12:18.259161+00:00
-- url     : https://prove2.me/theorems/8542217d-782c-5dd1-b6c9-669d59261ad9
-- title:
--   Inert Borel Eigenvalue Bounds: ps Fun U apply
-- statement:
--   The Inert Borel Eigenvalue Bounds construction uses the ps Fun U apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/InertEigenvalues/AbsEigB.lean#L149-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/InertEigenvalues/AbsEigB.lean#L149-L150

import Definitions.hex_19.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_EigInert
import Definitions.hex_a2.hex_75.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_ExtremeU
import Definitions.hex_6f.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_JacquetLemma
import Definitions.hex_79.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantHeckeOperatorsCommuteStatement
import Definitions.hex_c5.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsStrictDom
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_4c.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InertEigenvalues_AbsEigB
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG PositivityTheory.SphericalProduct
open scoped Classical
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.F.Eig.InertBorelEigenvalueBounds
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {σ : L →+* L} {n : ℕ}

theorem PositivityTheory.Rg.BcB.F.Eig.InertBorelEigenvalueBounds.psFunU_apply (q : ℕ) (β : Fin (n / 2) → ℂˣ) (g : GU σ n) (φ : GlobalTheory.LFun.psSpaceU σ q β) (x : GU σ n) :
    ((GlobalTheory.LFun.psFunU σ q β g φ : GlobalTheory.LFun.psSpaceU σ q β) : GU σ n → ℂ) x = (φ : GU σ n → ℂ) (x * g) := by sorry
