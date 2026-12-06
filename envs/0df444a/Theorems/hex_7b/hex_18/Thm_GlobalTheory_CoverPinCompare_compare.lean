-- Prove2me | Theorems.hex_7b.hex_18.Thm_GlobalTheory_CoverPinCompare_compare
-- name    : GlobalTheory.CoverPinCompare.compare
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:34:37.499431+00:00
-- url     : https://prove2.me/theorems/7b18e695-4335-5551-aa1a-7d7dd58e86ad
-- title:
--   Cover Pin Compare: compare
-- statement:
--   The Cover Pin Compare construction uses the compare property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCovPinNotIsXiDet.lean#L305-L333
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCovPinNotIsXiDet.lean#L305-L333

import Mathlib
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_df.hex_e2.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_RayContainment
import Definitions.hex_0e.hex_47.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_AdmissibleSmulIffOfCoprime
import Definitions.hex_e0.hex_71.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ExistsNotIntegralLie
import Definitions.hex_5a.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ShortSpanUnitOfExactValues
import Definitions.hex_95.hex_60.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDeltaDatumHigherLevel
import Definitions.hex_79.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ValuesAlgIffValuesUnitOfNe
import Definitions.hex_e2.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFiniteEtaleSurjectiveOfLaws
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEquivOfSumEq
import Definitions.hex_ca.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCovPinNotIsXiDet
import Theorems.hex_70.hex_81.Thm_GlobalTheory_ClsVal_Cmp_coe_incl
import Theorems.hex_df.hex_bd.Thm_GlobalTheory_ClsVal_Cmp_eq_incl
import Theorems.hex_93.hex_4b.Thm_GlobalTheory_ClsVal_Cmp_overBase_of_ne
import Theorems.hex_cb.hex_40.Thm_GlobalTheory_LevelTheta_Above_compare
import Theorems.hex_af.hex_2e.Thm_GlobalTheory_TransferCompare_compare
import Theorems.hex_46.hex_cc.Thm_P2M_GlobalTheory_ClsVal_Cmp_spMap_comp__43316dde567d
import Theorems.hex_e8.hex_b9.Thm_P2M_GlobalTheory_Frames_NonzeroGenerates_spMap_comp__4a0bc5d1b73d
import Theorems.hex_f7.hex_9e.Thm_P2M_GlobalTheory_Frames_SecCalc_spMap_comp__7a01e427db9f
import Theorems.hex_cd.hex_76.Thm_P2M_GlobalTheory_SecGlue_spMap_comp__8f671bc530ae
import Theorems.hex_0f.hex_ab.Thm_P2M_GlobalTheory_TanMod_spMap_comp__ec2060aa7fa9
import Theorems.hex_c6.hex_3b.Thm_P2M_GlobalTheory_ThetaClosed_spMap_comp__cc2d372c5419
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory GlobalTheory.CoverPinCompare
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.RayContainment
open GlobalTheory.ClsVal.Cmp (OverBase overBase_of_ne eq_incl coe_incl spMap_comp')
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {n : ℕ}

theorem GlobalTheory.CoverPinCompare.compare [StarRing (𝓞 E)] (hs : ∀ a : 𝓞 E, star a = H.bar a) (Xo : Moduli Dw l) (c : Coeff l) (n : ℕ)
    (σ : c.F →+* ℂ) :
    (∀ (Tup : Type) (Q : Tup → Finset (Ideal (𝓞 E))) (xi : Tup → (Ideal (𝓞 E) →*₀ c.F)) (I : Tup → Ideal (𝓞 E)),
      Odd (Dw.p + Dw.q) → l.A = 1 → (∀ t, IsTwist H (Q t) (xi t) ∧ Nat.Coprime (primeUnder (Q t)) l.M) →
      (∀ dδ : Tup → DeltaDat Xo c n, (∀ t, IsPinnedCover₂ (dδ t) σ (Q t) (xi t) (I t)) ↔
        CovPin Xo c dδ ∧ ∀ t, (dδ t).pd = primeUnder (Q t) ∧ (dδ t).I = I t ∧
          XiValues (dδ t) σ (modulus H (Q t)) (xi t) ∧ (dδ t).φδ = fun _ => 1) ∧
      ((∃ dδ : Tup → DeltaDat Xo c n, ∀ t, IsPinnedCover₂ (dδ t) σ (Q t) (xi t) (I t)) ↔
        ∃ dδ : Tup → DeltaDat Xo c n, CovPin Xo c dδ ∧ ∀ t, (dδ t).pd = primeUnder (Q t) ∧ (dδ t).I = I t ∧
          XiValues (dδ t) σ (modulus H (Q t)) (xi t))) ∧
    (∀ (d : DeltaDat Xo c n) (Q : Finset (Ideal (𝓞 E))) (xi : Ideal (𝓞 E) →*₀ c.F) (I : Ideal (𝓞 E)),
      1 ≤ Dw.p + Dw.q → IsTwist H Q xi → ((Nat.Coprime (primeUnder Q) l.M ∧ IsPinnedCover₂ d σ Q xi I) ↔
        (d.IsLev ∧ d.l₂.A = l.A ∧ OverBase d ∧ ∃ _ : StarRing (𝓞 E), IsNab d.Xo₂ d.c₂ d.nab₂) ∧
          d.pd = primeUnder Q ∧ d.I = I ∧ XiValues d σ (modulus H Q) xi ∧ d.φδ = fun _ => 1)) ∧
    (∀ d : DeltaDat Xo c n, CovPin Xo c (fun _ : Unit => d) → l.A = 1 ∧
      IsHalf H d.pd d.I ∧ Nat.Coprime d.pd l.M ∧ zeta (Nat.lcm (l.M * d.pd) l.A) ∈ c.F) ∧
    (∀ (d : DeltaDat Xo c n) (𝔣 : Ideal (𝓞 E)) (xi : Ideal (𝓞 E) →*₀ c.F), IsXiDet d σ 𝔣 xi →
      ∀ f : Rul d.Xo₂ d.c₂, IsXiDet { d with cδ := f } σ 𝔣 xi → f = d.cδ) ∧
    (∀ d : DeltaDat Xo c n, CovPin Xo c (fun _ : Unit => d) → ∀ (𝔣 : Ideal (𝓞 E)) (xi : Ideal (𝓞 E) →*₀ c.F),
      ∃ f : Rul d.Xo₂ d.c₂, CovPin Xo c (fun _ : Unit => { d with cδ := f }) ∧
        ¬ XiValues { d with cδ := f } σ 𝔣 xi) ∧
    (1 ≤ Dw.p + Dw.q → l.A = 1 → ∃ d : DeltaDat Xo c n, CovPin Xo c (fun _ : Unit => d) ∧
      ∀ Q : Finset (Ideal (𝓞 E)), IsPlaceSet H Q → Q.Nonempty → d.pd ≠ primeUnder Q) ∧
    (CoversExist → CoversExistOne) ∧ (CoversExistOne ↔ CoversExistOverPin) := by sorry
