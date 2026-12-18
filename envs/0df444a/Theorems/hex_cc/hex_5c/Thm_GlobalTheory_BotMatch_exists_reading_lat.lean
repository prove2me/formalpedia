-- Prove2me | Theorems.hex_cc.hex_5c.Thm_GlobalTheory_BotMatch_exists_reading_lat
-- name    : GlobalTheory.BotMatch.exists_reading_lat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:07:35.338582+00:00
-- url     : https://prove2.me/theorems/cc5cbd71-d3e7-509d-b572-3915e73e8c39
-- title:
--   Bot Match: exists reading lat
-- statement:
--   The Bot Match construction uses the exists reading lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/BotReading.lean#L85-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/BotReading.lean#L85-L178

import Mathlib
import Definitions.hex_7c.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TripleFrameBaseExists
import Definitions.hex_0c.hex_1e.Def_Development_AutomorphicArithmetic_LocalEmbeddings_BotReading
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.BotMatch
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model SplitsFully Chars HasExp)
open GlobalTheory.TripleDarboux
open GlobalTheory.TripleSpaceW (conjSub)
open GlobalTheory.SkewLat (scLat)

theorem GlobalTheory.BotMatch.exists_reading_lat {D : D7} {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1))
    {W W₁ X : HSp D} (A : Fr W) (A₁ : Fr W₁) (B : Fr X) {α β : (AE D)ˣ →* Circle} (h : IsTriple W W₁ X α β)
    {ωA : WRep W X} {ωB : WRep W₁ X} (hA : IsWeil ψ true W X β (β / α) ωA) (hB : IsWeil ψ false W₁ X α (α / β) ωB)
    {ΛW : Submodule (𝓞 D.host.E) (Fin W.rank → D.host.E)} {ΛW₁ : Submodule (𝓞 D.host.E) (Fin W₁.rank → D.host.E)}
    {ΛX : Submodule (𝓞 D.host.E) (Fin X.rank → D.host.E)} (sW : IsSelfDualC (sgn true W) ΛW) (sW₁ : IsSelfDualC W₁ ΛW₁)
    (sX : IsSelfDualC X ΛX) (Pw : Finset (Pl D.host.E))
    (hτ : ∀ v : Pl D.host.F, (∃ w ∈ Pw, w.under (𝓞 D.host.F) = v) → ∃ τ : D.host.E →ₐ[D.host.F] Fv D.host.F v,
      ∀ w ∈ Pw, w.under (𝓞 D.host.F) = v → GlobalTheory.AdelicU.splitPrime τ = w)
    (hram : ∀ w ∈ Pw, ¬ GlobalTheory.LFun.UnrAt (α / β) w)
    (hunr : ∀ w : Pl D.host.E, (∀ w' ∈ Pw, w'.under (𝓞 D.host.F) ≠ w.under (𝓞 D.host.F)) →
      GlobalTheory.LFun.UnrAt α w ∧ GlobalTheory.LFun.UnrAt β w) :
    ∃ (Bs : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base D.host.F D.host.E)
      (Γ : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Geo D.sp.cm.sig W.rank W₁.rank) (Xc : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Chars D.host.F D.host.E)
      (om : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep D.sp.cm.sig Γ.V Γ.W) (om' : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep D.sp.cm.sig Γ.V' Γ.W)
      (hr : GlobalTheory.TripleRead.IsReading ψ A A₁ B α β (finCongr h.rank.symm) Bs Γ Xc), GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsTriple Bs Γ Xc om om' ∧
      GlobalTheory.TripleRead.IsTransp ψ true Γ.M om ωA (finCongr h.rank.symm) (GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.conjU W 1 hr.JW)
        (GlobalTheory.TripleRead.toUX X (finCongr h.rank.symm) hr.JX) ∧
      GlobalTheory.TripleRead.IsTransp ψ false Γ.M' om' ωB (finCongr h.rank.symm) (GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.conjU W₁ (-1) hr.JW₁)
        (GlobalTheory.TripleRead.toUX X (finCongr h.rank.symm) hr.JX) ∧
      Γ.V.L = conjSub ΛW ∧ Γ.V'.L = conjSub ΛW₁ ∧
      (∀ y : Fin (W.rank + W₁.rank) → D.host.E,
        (fun a => y ((finCongr h.rank.symm).symm a)) ∈ scLat D.host.AA ΛX → y ∈ Γ.W.L) ∧
      Xc.T = Bs.P ∧ ∀ w, w ∈ Pw ↔ ∃ v : Bs.P, GlobalTheory.AdelicU.splitPrime (Bs.τ v) = w := by sorry
