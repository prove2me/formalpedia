-- Prove2me | Theorems.hex_6a.hex_61.Thm_GlobalTheory_KeyTheta_prodSec_agree
-- name    : GlobalTheory.KeyTheta.prodSec_agree
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:23:22.459369+00:00
-- url     : https://prove2.me/theorems/6a61fbfd-4553-5092-aa92-288657b7c403
-- title:
--   Key Theta: prod Sec agree
-- statement:
--   The Key Theta construction uses the prod Sec agree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGluedThetaSectionNonzeroEveryFibre.lean#L250-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGluedThetaSectionNonzeroEveryFibre.lean#L250-L285

import Mathlib
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_b9.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSecOnPowerOfLocalBases
import Definitions.hex_48.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSecOnOfPowOne
import Definitions.hex_b1.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGluedThetaSectionNonzeroEveryFibre
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.KeyEven
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
noncomputable section

theorem GlobalTheory.KeyTheta.prodSec_agree : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] (S : ZH.ThetaSys o Ω) (ρ : S.Real) (M : ZH.RatModel o Ω) (U₀ : M.Z.Opens) (EE : M.Lat S.J) (Zh : ZH.ZHOut ρ M U₀ EE), (U₀ : Set M.Z).Nonempty → ∀ (δ : LB M.Z) (t : S.Gam → δ.Sec), ZM.SecCoord δ t M.pt S.th → ∀ (a b : S.Gam) (W W' : M.Z.Opens) (σ : ∀ j, Γ(Zh.G.left, Zh.G.hom ⁻¹ᵁ W ⊓ (GlobalTheory.KeyTheta.L1 Zh.L.L).U j)) (σ' : ∀ j, Γ(Zh.G.left, Zh.G.hom ⁻¹ᵁ W' ⊓ (GlobalTheory.KeyTheta.L1 Zh.L.L).U j)), σ ∈ secOn (GlobalTheory.KeyTheta.L1 Zh.L.L) (Zh.G.hom ⁻¹ᵁ W) → σ' ∈ secOn (GlobalTheory.KeyTheta.L1 Zh.L.L) (Zh.G.hom ⁻¹ᵁ W') → ZH.GenVal ρ M U₀ Zh.u₀ Zh.G Zh.φ Zh.L.L Zh.w 1 (fun _ : Unit => ρ.th₁) (fun _ => (S.th a)⁻¹) _ σ → ZH.GenVal ρ M U₀ Zh.u₀ Zh.G Zh.φ Zh.L.L Zh.w 1 (fun _ : Unit => ρ.th₁) (fun _ => (S.th b)⁻¹) _ σ' → ∀ (k l : δ.ι) (hk : M.Z.basicOpen ((t a).f k) ≤ W) (hl : M.Z.basicOpen ((t b).f l) ≤ W') (p : (CechPic.tens Zh.L.L (δ.pull Zh.G.hom)).ι), resG Zh.G.left (inf_le_inf_right _ inf_le_left : (Zh.G.hom ⁻¹ᵁ M.Z.basicOpen ((t a).f k) ⊓ Zh.G.hom ⁻¹ᵁ M.Z.basicOpen ((t b).f l)) ⊓ (CechPic.tens Zh.L.L (δ.pull Zh.G.hom)).U p ≤ Zh.G.hom ⁻¹ᵁ M.Z.basicOpen ((t a).f k) ⊓ (CechPic.tens Zh.L.L (δ.pull Zh.G.hom)).U p) (GlobalTheory.KeyTheta.prodSec Zh.G.hom Zh.L.L δ hk σ (t a) p) = resG Zh.G.left (inf_le_inf_right _ inf_le_right : (Zh.G.hom ⁻¹ᵁ M.Z.basicOpen ((t a).f k) ⊓ Zh.G.hom ⁻¹ᵁ M.Z.basicOpen ((t b).f l)) ⊓ (CechPic.tens Zh.L.L (δ.pull Zh.G.hom)).U p ≤ Zh.G.hom ⁻¹ᵁ M.Z.basicOpen ((t b).f l) ⊓ (CechPic.tens Zh.L.L (δ.pull Zh.G.hom)).U p) (GlobalTheory.KeyTheta.prodSec Zh.G.hom Zh.L.L δ hl σ' (t b) p) := by sorry
