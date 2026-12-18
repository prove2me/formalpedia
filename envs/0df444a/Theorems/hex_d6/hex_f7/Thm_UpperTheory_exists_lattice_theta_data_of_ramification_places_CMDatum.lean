-- Prove2me | Theorems.hex_d6.hex_f7.Thm_UpperTheory_exists_lattice_theta_data_of_ramification_places_CMDatum
-- name    : UpperTheory.exists_lattice_theta_data_of_ramification_places_CMDatum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:07:57.058111+00:00
-- url     : https://prove2.me/theorems/d6f7bd23-2357-52b5-a60f-79a6cea214b3
-- title:
--   Upper Theory: exists lattice theta data of ramification places CMDatum
-- statement:
--   The Upper Theory construction uses the exists lattice theta data of ramification places CMDatum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsLatticeThetaDataOfRamificationPlacesCMDatu.lean#L138-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsLatticeThetaDataOfRamificationPlacesCMDatu.lean#L138-L212

import Mathlib
import Definitions.hex_43.hex_44.Def_Development_AutomorphicArithmetic_LocalEmbeddings_FinMatchDefs
import Definitions.hex_7c.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TripleFrameBaseExists
import Definitions.hex_53.hex_b7.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsLatticeThetaDataOfRamificationPlacesCMDatu
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints GlobalTheory.Grid GlobalTheory.ChainFr GlobalTheory.SquareComm GlobalTheory.FinMatch
open scoped TensorProduct ComplexConjugate GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Classical
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model piW chrW unifAt latAtV At SInf)
open GlobalTheory.TripleRead (thO ptO)
open GlobalTheory.AdelicU (evFin splitPrime)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
attribute [-instance] Formalism.IndefR.Fin.intEF

theorem UpperTheory.exists_lattice_theta_data_of_ramification_places_CMDatum :
    ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) →
        ∀ (W W₁ X : HSp D) (A : Fr W) (A₁ : Fr W₁) (B : Fr X) (α β : (AE D)ˣ →* Circle), IsTriple W W₁ X α β →
        ∀ (ωA : WRep W X) (ωB : WRep W₁ X), IsWeil ψ true W X β (β / α) ωA → IsWeil ψ false W₁ X α (α / β) ωB →
        ∀ (ΛW : Submodule (𝓞 D.host.E) (Fin W.rank → D.host.E)) (ΛW₁ : Submodule (𝓞 D.host.E) (Fin W₁.rank → D.host.E))
          (ΛX : Submodule (𝓞 D.host.E) (Fin X.rank → D.host.E)), IsSelfDualC W ΛW → IsSelfDualC W₁ ΛW₁ → IsSelfDualC X ΛX →
        ∀ (S : Finset (HeightOneSpectrum (𝓞 D.host.E))),
        (∀ v ε, IsPlaceIdem D v ε → ((∃ w ∈ S, w.under (𝓞 D.host.F) = v) → ¬ GlobalTheory.WeilParts.UnramAt ε (α / β)) ∧
          ((∀ w ∈ S, w.under (𝓞 D.host.F) ≠ v) → GlobalTheory.WeilParts.UnramAt ε α ∧ GlobalTheory.WeilParts.UnramAt ε β)) →
        ∀ e : Fin (W.rank + W₁.rank) ≃ Fin X.rank,
          ∃ (Bs : Base D.host.F D.host.E)
            (Γ : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Geo D.sp.cm.sig W.rank W₁.rank) (Xc : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Chars D.host.F D.host.E)
            (om : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep D.sp.cm.sig Γ.V Γ.W) (om' : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep D.sp.cm.sig Γ.V' Γ.W)
            (h : GlobalTheory.TripleRead.IsReading ψ A A₁ B α β e Bs Γ Xc), GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsTriple Bs Γ Xc om om' ∧
            GlobalTheory.TripleRead.IsTransp ψ true Γ.M om ωA e (GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.conjU W 1 h.JW) (GlobalTheory.TripleRead.toUX X e h.JX) ∧
            GlobalTheory.TripleRead.IsTransp ψ false Γ.M' om' ωB e (GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.conjU W₁ (-1) h.JW₁) (GlobalTheory.TripleRead.toUX X e h.JX) ∧
            IsLat e Γ.V Γ.W ΛW ΛX ∧ IsLat e Γ.V' Γ.W ΛW₁ ΛX ∧ Xc.T = Bs.P ∧
            (∀ v, v ∈ Bs.P ↔ ∃ w ∈ S, w.under (𝓞 D.host.F) = v) ∧ ∀ v : Bs.P, splitPrime (Bs.τ v) ∈ S := by sorry
