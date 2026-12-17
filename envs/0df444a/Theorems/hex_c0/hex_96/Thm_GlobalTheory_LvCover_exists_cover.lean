-- Prove2me | Theorems.hex_c0.hex_96.Thm_GlobalTheory_LvCover_exists_cover
-- name    : GlobalTheory.LvCover.exists_cover
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:18:56.58749+00:00
-- url     : https://prove2.me/theorems/c096d5f3-a734-5e7d-83bf-b06e517cdff8
-- title:
--   Lv Cover: exists cover
-- statement:
--   The Lv Cover construction uses the exists cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ImportsSide.lean#L16-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ImportsSide.lean#L16-L44

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_78.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalCoeffF
import Definitions.hex_75.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGoodMapLevelCoverWeightZeroStatement
import Definitions.hex_f9.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGoodMapLevelDividesStatement
import Definitions.hex_3b.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGoodMapSideCoverStatement
import Definitions.hex_43.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImportsSide
import Theorems.hex_5b.hex_28.Thm_GlobalTheory_AffineCover_exists_cover
import Theorems.hex_d9.hex_d8.Thm_GlobalTheory_Algebraise_exists_cover
import Theorems.hex_fa.hex_45.Thm_GlobalTheory_AmpleSpread_exists_cover
import Theorems.hex_df.hex_e6.Thm_GlobalTheory_FrameGen_Rel_refl
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_d9.hex_a0.Thm_GlobalTheory_GenericKTriv_exists_cover
import Theorems.hex_6b.hex_da.Thm_GlobalTheory_IsAmpleLB_exists_cover
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_fc.hex_42.Thm_GlobalTheory_LevelQuotRep_exists_cover
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_ba.hex_90.Thm_GlobalTheory_PolFibre_refl
import Theorems.hex_bd.hex_e1.Thm_GlobalTheory_ProductAcyclic_exists_cover
import Theorems.hex_e6.hex_f3.Thm_GlobalTheory_RaisedAmple_exists_cover
import Theorems.hex_61.hex_cb.Thm_GlobalTheory_UU_PullB_refl
import Theorems.hex_30.hex_56.Thm_GlobalTheory_ZM_TMap_refl
import Theorems.hex_36.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_cover

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.LvCover

theorem GlobalTheory.LvCover.exists_cover : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l)
    (Z : ∀ (l : Level H) (c : Coeff l), (∀ p : ℕ, p.Prime → l.GoodAt p) → GMod (Xo l) c)
    (l₁ : Level H) (c₁ : Coeff l₁) (h₁ : ∀ p : ℕ, p.Prime → l₁.GoodAt p)
    (l₂ : Level H) (c₂ : Coeff l₂) (h₂ : ∀ p : ℕ, p.Prime → l₂.GoodAt p),
    ∃ (l : Level H) (c : Coeff l) (hg : ∀ p : ℕ, p.Prime → l.GoodAt p) (b₁ : 𝓞 c₁.F →+* 𝓞 c.F) (b₂ : 𝓞 c₂.F →+* 𝓞 c.F)
      (r₁ : (Xo l).XF c ⟶ (Xo l₁).XF c₁) (r₂ : (Xo l).XF c ⟶ (Xo l₂).XF c₂)
      (_ : TwMap (RingEquiv.refl (𝓞 E)) (Z l c hg).oF.t (Z l₁ c₁ h₁).oF.t r₁)
      (_ : TwMap (RingEquiv.refl (𝓞 E)) (Z l c hg).oF.t (Z l₂ c₂ h₂).oF.t r₂),
      b₁.Finite ∧ b₂.Finite ∧ Function.Surjective r₁ ∧ Function.Surjective r₂ ∧
      r₁ ≫ (Z l₁ c₁ h₁).j ≫ (Z l₁ c₁ h₁).s = (Z l c hg).j ≫ (Z l c hg).s ≫ spMap b₁ ∧
      r₂ ≫ (Z l₂ c₂ h₂).j ≫ (Z l₂ c₂ h₂).s = (Z l c hg).j ≫ (Z l c hg).s ≫ spMap b₂ := by sorry
