-- Prove2me | Theorems.hex_c0.hex_d2.Thm_GlobalTheory_TriFrame_exists_flagPair
-- name    : GlobalTheory.TriFrame.exists_flagPair
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T00:18:12.155059+00:00
-- url     : https://prove2.me/theorems/c0d223b7-f7d5-50e7-96e9-0b10dc1dd4dc
-- title:
--   Tri Frame: exists flag Pair
-- statement:
--   The Tri Frame construction uses the exists flag Pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClsDivSymmPair.lean#L24-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClsDivSymmPair.lean#L24-L57

import Mathlib
import Definitions.hex_6b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTriSelf
import Definitions.hex_9f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlagOfTriangularFramesStatement
import Definitions.hex_5f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularFrameGradedPieceStatement
import Definitions.hex_ce.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleClassOfTriangularFrameStatement
import Definitions.hex_79.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIsoTriangularLineClassesStatement
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorizationThroughSubbundleStatement
import Definitions.hex_26.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlagPairGenericIsoStatement
import Definitions.hex_0a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClsDivSymmPair
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_20.hex_c1.Thm_GlobalTheory_FlagPairOfHom_exists_flagPair
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_3f.hex_3d.Thm_GlobalTheory_SS_Translates_Ext_div
import Theorems.hex_1b.hex_f1.Thm_GlobalTheory_SectionCount_PolyHom_div
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_78.hex_42.Thm_GlobalTheory_WeightGen_HasGen_div
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.Vert GlobalTheory.TriFrame GlobalTheory.FlagCell
open GlobalTheory.Twist (resM)
open GlobalTheory GlobalTheory.TriFrame
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Vert.Model O}

theorem GlobalTheory.TriFrame.exists_flagPair {A : B.X.Opens} (hA : genericPoint B.X ∈ A) {E E' : B.X.Modules} (ψ : E' ⟶ E)
    [IsIso (B.genRes.map ψ)] {r : ℕ} {s : Fin r → Γ(E', A)} (hs' : IsFrame s) (hs : IsFrame fun i => ψ.app A (s i))
    {L L' : Fin r → LB B.X} (hL : ∀ i, (L i).IsLB) (hL' : ∀ i, (L' i).IsLB) {ρ : ∀ i k, Γ(B.X, A ⊓ (L i).U k)}
    {ρ' : ∀ i k, Γ(B.X, A ⊓ (L' i).U k)} (hρ : ∀ i, IsGenOn A (L i) (ρ i)) (hρ' : ∀ i, IsGenOn A (L' i) (ρ' i))
    (hT : Tri hs L ρ) (hT' : Tri hs' L' ρ') :
    ∃ P : Vert.Model.FlagPair (Vert.Model.GenIso.ofHom ψ) r, ∀ i,
      CechPic.cls _ (P.fl.isLB_root i) = CechPic.cls _ (hL i) ∧ CechPic.cls _ (P.fl'.isLB_root i) = CechPic.cls _ (hL' i) ∧
      ∀ D : VertDiv B, IsRatio A D (L i) (L' i) (ρ i) (ρ' i) → (P.div i).cls = D.cls := by sorry
