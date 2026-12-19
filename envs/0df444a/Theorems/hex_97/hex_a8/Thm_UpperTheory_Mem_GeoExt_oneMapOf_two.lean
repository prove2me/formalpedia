-- Prove2me | Theorems.hex_97.hex_a8.Thm_UpperTheory_Mem_GeoExt_oneMapOf_two
-- name    : UpperTheory.Mem.GeoExt.oneMapOf_two
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T12:54:14.214907+00:00
-- url     : https://prove2.me/theorems/97a8046b-af87-5946-9295-4deb59e48fdc
-- title:
--   Geo Ext: one Map Of two
-- statement:
--   The Geo Ext construction uses the one Map Of two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/SemilinearForms/GeoExtTies.lean#L40-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/SemilinearForms/GeoExtTies.lean#L40-L68

import Mathlib
import Definitions.hex_44.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivLift
import Definitions.hex_31.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadingEqZero
import Definitions.hex_64.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EquivAllEnl
import Definitions.hex_fe.hex_e5.Def_Development_AutomorphicArithmetic_UnitTensorPairings_GeometricActionOverCoefficientExtension
import Definitions.hex_7c.hex_6f.Def_Development_AutomorphicArithmetic_UnitTensorPairings_ThetaLiftDataOverCoefficientExtension
import Definitions.hex_5f.hex_4f.Def_Development_AutomorphicArithmetic_UnitTensorPairings_CuspSectionsOverCoefficientExtension
import Definitions.hex_ab.hex_2e.Def_Development_AutomorphicArithmetic_SemilinearForms_GeoExtTies
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_SymLin_Rep_out
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr
open Formalism.IndefR.FWT Formalism.L2.Pj Formalism.IndefR.Mult GlobalTheory.RealGeo
set_option maxHeartbeats 4000000
open GlobalTheory.OneMapAll GlobalTheory.AdTh GlobalTheory.Mem.R3.Rw.GeoTies
open UpperTheory UpperTheory.Mem UpperTheory.Mem.GeoExt
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {T : CoreJ D} [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F} {i : Fin D.R.m}
variable {D' : D7} {G' : Type} [Group G'] [Fintype G'] {Pl0' T0' : Type} {A' : FamIn D'.what₂.LL G' Pl0' T0' D'.R.m}
  {T' : CoreJ D'} [Algebra T'.Q.c.F D'.what₂.LL] {R' : RealDat D' A' T'.Q.c.F} {κ' : ∀ i : Fin D'.R.m, WeightFamilies.Wt D' ((i : ℕ) + 1)}
  {v₀' : ∀ (i : Fin D'.R.m) (σ : D'.what₂.LL →+* ℂ), (R'.MW i σ).Vec} {i' : Fin D'.R.m}
set_option maxHeartbeats 2000000

theorem UpperTheory.Mem.GeoExt.oneMapOf_two (hR : PreChar R') (hchi : R'.grp_chiW) (hT : TieIn T' R' κ' v₀')
    (O' : OMDat T'.toCore R' i' Unit (fun _ => A'.μ0)) (hF : O'.c'.F = D'.what₂.embLL.toRatAlgHom.fieldRange)
    (hP' : O'.Pins (κ' i') (v₀' i' (sg0 D' A')) (iotaW T' i') (T'.x₀ ((i' : ℕ) + 1) O'.s0))
    {cE' : (T'.U ((i' : ℕ) + 1) O'.s0).Comp → ℂ} (hU : ∀ k, ‖cE' k‖ = 1) (hE : O'.EquivAt (κ' i') cE')
    (O : OMDat T.toCore R i Unit (fun _ => A.μ0)) {κ : WeightFamilies.Wt D ((i : ℕ) + 1)} {v₀ : (R.MW i (sg0 D A)).Vec} {ι x₀}
    (hP : O.Pins κ v₀ ι x₀) {cE : (T.U ((i : ℕ) + 1) O.s0).Comp → ℂ} (h : O.OneMapOf κ v₀ cE 1)
    (hV : R.models_HV) (hj : R.models_jV) (hL : Set.range D.what₂.embLL ⊆ Set.range D'.what₂.embLL) (hO : OmOver O O')
    (φ : G ≃* G') (pt : AutQ (Wc D' i') → AutQ (Wc D i)) (e : (R.HV i A.μ0).H ≃ₗ[ℂ] (R'.HV i' A'.μ0).H)
    (he : ∀ y, HEq (e y) y ∧ ∀ q, R'.thF i' A'.μ0 (e y) (v₀' i' (sg0 D' A')) q.out = R.thF i A.μ0 y v₀ (pt q).out)
    (hf : ∀ (c : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff T.Q.l) (hle : O.c'.F ≤ c.F), HEq O'.c' c →
      ∀ f ∈ sec (T.Q.Xo ((i : ℕ) + 1)) O.c' (wtA κ) (Vc D i).rank,
        ∃ f' ∈ sec (T'.Q.Xo ((i' : ℕ) + 1)) O'.c' (wtA (κ' i')) (Vc D' i').rank, HEq f' (GlobalTheory.FieldBC.rulBC hle f) ∧ ∀ z q,
          (lieFac (T'.Q.Dw ((i' : ℕ) + 1)) (xiR D') (wtA (κ' i')) : ℂ) * adOver O' cE' (actLev O'.c' O'.lev2 (φ z) f') q.out =
            (lieFac (T.Q.Dw ((i : ℕ) + 1)) (xiR D) (wtA κ) : ℂ) * adOver O cE (actLev O.c' O.lev2 z f) (pt q).out) :
    O'.OneMapOf (κ' i') (v₀' i' (sg0 D' A')) cE' 1 := by sorry
