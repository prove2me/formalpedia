-- Prove2me | Theorems.hex_6e.hex_cb.Thm_PositivityTheory_Rg_BcB_F_Eig_InertBorelEigenvalueBounds_iInf_maxGenEig_ne_bot
-- name    : PositivityTheory.Rg.BcB.F.Eig.InertBorelEigenvalueBounds.iInf_maxGenEig_ne_bot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:32:31.770598+00:00
-- url     : https://prove2.me/theorems/6ecb0591-1f8f-5cf6-b1ca-a4142a3826ff
-- title:
--   Inert Borel Eigenvalue Bounds: i Inf max Gen Eig ne bot
-- statement:
--   The Inert Borel Eigenvalue Bounds construction uses the i Inf max Gen Eig ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/InertEigenvalues/AbsEigB.lean#L17-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/InertEigenvalues/AbsEigB.lean#L17-L56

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

theorem PositivityTheory.Rg.BcB.F.Eig.InertBorelEigenvalueBounds.iInf_maxGenEig_ne_bot {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    {ι : Type} (f : ι → Module.End ℂ X) (hc : ∀ i j, Commute (f i) (f j)) (ξ : ι → ℂ)
    (μ : Module.Dual ℂ X) (hμ : μ ≠ 0) (hμf : ∀ i x, μ (f i x) = ξ i * μ x) :
    ⨅ i, (f i).maxGenEigenspace (ξ i) ≠ ⊥ := by sorry
