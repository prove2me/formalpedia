-- Prove2me | Theorems.hex_a5.hex_4a.Thm_PositivityTheory_Rg_BcB_N3_PseStage_coordL_lTensor
-- name    : PositivityTheory.Rg.BcB.N3.PseStage.coordL_lTensor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:56:56.991914+00:00
-- url     : https://prove2.me/theorems/a54a0972-4f67-5ba6-af07-f40ccab7dd51
-- title:
--   Pse Stage: coord L l Tensor
-- statement:
--   The Pse Stage construction uses the coord L l Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/SphericalEmbeddings/PseStageA.lean#L22-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/SphericalEmbeddings/PseStageA.lean#L22-L31

import Definitions.hex_e8.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_StageLift
import Definitions.hex_f1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SatakeParameterSphericalProductSpehQuotients
import Definitions.hex_e1.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrincipalSeriesAppendEquivParabolicProduct
import Definitions.hex_9d.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsGenericOfInjective
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_3e.hex_d9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_PseStageA
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel
open scoped TensorProduct
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.N3 PositivityTheory.Rg.BcB.N3.PseStage
open PositivityTheory.Rg.BcB.N3 PositivityTheory.Rg.BcB.N3.Pse
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {U X Y : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

theorem PositivityTheory.Rg.BcB.N3.PseStage.coordL_lTensor {ι : Type} [DecidableEq ι] (b : Module.Basis ι ℂ U) (g : X →ₗ[ℂ] Y) (v : U ⊗[ℂ] X) :
    TensorProduct.equivFinsuppOfBasisLeft b (LinearMap.lTensor U g v) =
      Finsupp.mapRange g (map_zero g) (TensorProduct.equivFinsuppOfBasisLeft b v) := by sorry
