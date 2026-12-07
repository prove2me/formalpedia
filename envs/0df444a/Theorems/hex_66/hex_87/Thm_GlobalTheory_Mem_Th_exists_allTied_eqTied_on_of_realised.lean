-- Prove2me | Theorems.hex_66.hex_87.Thm_GlobalTheory_Mem_Th_exists_allTied_eqTied_on_of_realised
-- name    : GlobalTheory.Mem.Th.exists_allTied_eqTied_on_of_realised
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:26:58.896869+00:00
-- url     : https://prove2.me/theorems/6687b68e-1462-5b30-a526-83f327f2ad12
-- title:
--   Th: exists all Tied eq Tied on of realised
-- statement:
--   The Th construction uses the exists all Tied eq Tied on of realised property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsAllTiedEqTiedOnOfRealised.lean#L28-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsAllTiedEqTiedOnOfRealised.lean#L28-L52

import Mathlib
import Definitions.hex_49.hex_28.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSplittingCharacterSelf
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_84.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PetIntOfCuspRapidDecay
import Definitions.hex_e7.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumNormEmb
import Definitions.hex_a9.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasureLeOfCover
import Definitions.hex_bc.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueIsStdChar
import Definitions.hex_63.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypAddOfDiscreteSeries
import Definitions.hex_22.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicWeilRepresentationWithRulesExistsStatement
import Definitions.hex_9f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToTWsmallZero
import Definitions.hex_a6.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTow
import Definitions.hex_3f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRealPlaceRecordTied
import Definitions.hex_64.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilOnEqExOfKnownTheorem
import Definitions.hex_df.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsDetRoot
import Definitions.hex_6e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftAutEq
import Definitions.hex_a2.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqualRankSplittingCharsAdmissibleMulRight
import Definitions.hex_fe.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRealisedE
import Definitions.hex_09.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaChrTied
import Definitions.hex_51.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAllTiedEqTiedOnOfRealised
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Th

theorem GlobalTheory.Mem.Th.exists_allTied_eqTied_on_of_realised {D : D7} (ht : TypAdd D)
    (hW : ∀ ψ, IsStdChar D ψ (-1) → ∃ Wf : WeilFun D ψ, Wf.EqRank) (hT : Nonempty (Tow D)) (hX : RealisedExE D)
    (hA : ∃ A : ProvA, ProvisionCompatibility D A) (C : Formalism.L2.Host.CharFrame D) (xi : D.what₂.Tup → Formalism.L2.Host.HChar D.host.E)
    (U : Set D.what₂.Tup) (hr : RealTied D) (hR : (∀ θ : InfF D, IsInfFam θ → ∀ ψ, IsStdChar D ψ (-1) → ∀ Wf : WeilFun D ψ, ∃ Rc : RecFun D θ ψ, Rc.ChrIs C xi ∧ Rc.IoTie Wf ∧ ∀ μ ∈ U, ∀ j, j ≤ D.R.m → ∀ x y : D.what₂.Mult μ j, GlobalTheory.IndefiniteRowSideFullHecke.SplittingKernelQuotients.IsQuotInt (D.sp.Y j) (Rc.mY μ j * Rc.petC (D.sp.Y j)) (fun h => star ((Rc.row μ j x).1 h) * (Rc.row μ j y).1 h) (inner ℂ x y))) :
    ∃ X : ThetaX D, X.TieIo ∧ (∀ μ ∈ U, ∀ j, j ≤ D.R.m → ∀ x y : D.what₂.Mult μ j,
      X.petY μ j ((X.rowAF μ j x : X.cusp _) : X.AF _) (X.rowAF μ j y) = inner ℂ x y) ∧
      ∃ (A : ProvA) (a : AllTied D X A), WeilThetaCompatibility a.W ∧
      ∀ (nch : NChoice D) (Tp : Formalism.L2.Host.TupTied D C nch), Tp.xi = xi →
        ∃ H : Formalism.L2.Host.ThetaChrTied D C nch Tp X, ∀ c, Formalism.IndefR.Links.ChrEq (a.T.eChr c) (H.eChr c) := by sorry
