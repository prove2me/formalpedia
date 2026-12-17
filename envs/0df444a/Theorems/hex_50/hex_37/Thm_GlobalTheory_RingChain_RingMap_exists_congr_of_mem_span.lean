-- Prove2me | Theorems.hex_50.hex_37.Thm_GlobalTheory_RingChain_RingMap_exists_congr_of_mem_span
-- name    : GlobalTheory.RingChain.RingMap.exists_congr_of_mem_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:05:12.052163+00:00
-- url     : https://prove2.me/theorems/503763c2-37b2-5e71-bf26-d5f4f245a031
-- title:
--   Ring Map: exists congr of mem span
-- statement:
--   The Ring Map construction uses the exists congr of mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingChainMap.lean#L161-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingChainMap.lean#L161-L192

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfCompEqSmul
import Definitions.hex_36.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfThetaPhiInv
import Definitions.hex_73.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingChainMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector
open scoped TensorProduct Pointwise ChangeOfRings
open GlobalTheory GlobalTheory.RingChain GlobalTheory.RingChain.RingMap
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat

theorem GlobalTheory.RingChain.RingMap.exists_congr_of_mem_span {A A' R R' : Type} [CommRing A] [CommRing A'] [CommRing R] [CommRing R'] [Algebra A R]
    [Algebra A' R'] (φ : A →+* A') (σ : R →+* R') (hφ : ∀ a, σ (algebraMap A R a) = algebraMap A' R' (φ a)) {k h : ℕ}
    (e : k = h) (π : A) (hπ : ModIso R π) (hπ' : ModIso R' (φ π)) (H : Submodule R (Fin k → R))
    (hH : ∀ y, algebraMap A R π • y ∈ H) (L : Submodule A (Fin h → A))
    (hL : ∀ x : Fin h → A, (fun i => algebraMap A R (x (Fin.cast e i))) ∈ H → x ∈ L) {z : Fin k → R'}
    (hz : z ∈ Submodule.span R' (piMap σ (Fin k) '' (H : Set (Fin k → R)))) :
    ∃ a ∈ Submodule.span A' (piMap φ (Fin h) '' (L : Set (Fin h → A))),
      ∀ j, algebraMap A' R' (φ π) ∣ z (Fin.cast e.symm j) - algebraMap A' R' (a j) := by sorry
