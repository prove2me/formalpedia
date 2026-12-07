-- Prove2me | Theorems.hex_74.hex_40.Thm_UpperTheory_stdSectionFirst_eq_prod_local
-- name    : UpperTheory.stdSectionFirst_eq_prod_local
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:29:13.908353+00:00
-- url     : https://prove2.me/theorems/74401267-537a-5079-8d96-af4e3c97aec9
-- title:
--   Upper Theory: std Section First eq prod local
-- statement:
--   The Upper Theory construction uses the std Section First eq prod local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/StdSectionFirstEqProdLocal.lean#L62-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/StdSectionFirstEqProdLocal.lean#L62-L110

import Mathlib
import Definitions.hex_7b.hex_a2.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ComplEquivEvW
import Definitions.hex_7f.hex_17.Def_Development_AutomorphicArithmetic_DivisorFrames_MemIntAdelesAndIdealIffSplitEmbeddings
import Definitions.hex_99.hex_51.Def_Development_AutomorphicArithmetic_DivisorFrames_UnitCharIdempotentSumEqProdUnitInd
import Definitions.hex_74.hex_bd.Def_Development_AutomorphicArithmetic_DivisorFrames_StdSectionFirstEqProdLocal
import Theorems.hex_7a.hex_5a.Thm_GlobalTheory_GaugeEx_HermMod_Scales_id
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix ValuativeRel
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels ComplexConjugate
open GlobalTheory.FunObj GlobalTheory.StdFrames GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.SplitTie
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep Acts SInf At piW chrW)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem UpperTheory.stdSectionFirst_eq_prod_local :
    ∀ (D : D7) (ε : AE D) (Pw : Finset (Pl D.host.E)), IsIdemSum ε Pw → ∀ (ι : Type) [Fintype ι] (pl : ι → Pl D.host.F)
        (τ : ∀ i, D.host.E →ₐ[D.host.F] Fv D.host.F (pl i)), (∀ w, w ∈ Pw ↔ ∃ i, splitPrime (τ i) = w) →
        Function.Injective (fun i => splitPrime (τ i)) → ∀ (c : Pl D.host.E → ℕ) (ν : (AE D)ˣ →* Circle) (A WW : HSp D) (βA : GL (Fin A.rank) (Lev.EAf D))
          (βW : GL (Fin WW.rank) (Lev.EAf D)) (a' : ℕ) (hk : A.rank + a' = WW.rank) (x : WO A WW), IsHalf ε x →
          GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle.stdFst ν ε (∏ w ∈ Pw, w.asIdeal ^ c w) A WW βA βW x =
            ∏ i, GlobalTheory.StdPairCone.stdA (chrW ν (τ i)) (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.unifAt (pl i)) (c (splitPrime (τ i))) A.rank a'
              ((((frMapO A WW βA βW x).map (GlobalTheory.BotMatch.evW (τ i)))ᵀ).submatrix id (finCongr hk)) := by sorry
