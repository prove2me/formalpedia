-- Prove2me | Theorems.hex_d8.hex_61.Thm_GlobalTheory_LengthTie_ila_le
-- name    : GlobalTheory.LengthTie.ila_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:13:42.918278+00:00
-- url     : https://prove2.me/theorems/d861408a-ffd9-58f4-b3a1-265219bb3652
-- title:
--   Length Tie: ila le
-- statement:
--   The Length Tie construction uses the ila le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/LengthsAtPrimesLeFunctionFieldDataOfCurve.lean#L270-L452
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/LengthsAtPrimesLeFunctionFieldDataOfCurve.lean#L270-L452

import Mathlib
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_46.hex_91.Def_Formalism_LocalToGlobal_ProjectiveLattices_HtXfer
import Definitions.hex_6d.hex_ce.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompTie
import Definitions.hex_df.hex_11.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHInst
import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
import Definitions.hex_ee.hex_92.Def_Formalism_LocalToGlobal_ProjectiveLattices_CombAlgOfCombBound
import Definitions.hex_ca.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_KTFiniteDimensional
import Definitions.hex_ab.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HDiscAD
import Definitions.hex_ae.hex_4b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_AlgebraMapOLInjective
import Definitions.hex_c6.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_OpIsDVR
import Definitions.hex_9e.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_ValuationResidueLemmas
import Definitions.hex_6b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AlgebraicCurves_PlacesRestrictInjective
import Definitions.hex_e3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RangeMulStep
import Definitions.hex_0e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RealisationValuesEqValuedPointOrdersStatement
import Definitions.hex_80.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LengthQuotientLeOfOrderBound
import Definitions.hex_19.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ValuationEqOrdAndEqZero
import Definitions.hex_b6.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_GaussRingCompletionRename
import Definitions.hex_f9.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRingHomTensorOmSOfPoint
import Definitions.hex_9a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSectionMaps
import Definitions.hex_eb.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LengthsAtPrimesLeFunctionFieldDataOfCurve
import Theorems.hex_2c.hex_cd.Thm_GlobalTheory_AmpleLocal_Sc_ratio
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_50.hex_d4.Thm_GlobalTheory_GenDescent_Compat_ratio
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_de.hex_8a.Thm_GlobalTheory_UT_CoefField_HE_ratio
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.T0 (TVar SVar OmS KTp KTf sImg sHom)
open scoped TensorProduct
open GlobalTheory GlobalTheory.LengthTie
open ReciprocityTheory.ChartRestriction.G.T0 (Data ratio OT)
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
  {ι : Type} [Fintype ι] {Ω : ι → Type} [∀ c, Field (Ω c)] [∀ c, Algebra B.KO (Ω c)]
  {WT : Type} [AddCommGroup WT]
  {A : ι → Type} [∀ c, CommRing (A c)] [∀ c, Algebra (Ω c) (A c)] [∀ c, Algebra B.KO (A c)]
  [∀ c, Algebra (𝓞 B.KO) (A c)] {𝒜 : (c : ι) → WT → Submodule (Ω c) (A c)}
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

theorem GlobalTheory.LengthTie.ila_le (G : GlobalFamilyData X ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO)) (Q : LocalPointData G la)
    (gF : ∀ Z, X.Forms →ₐ[B.KO] Ω Z) (d : Data B.KO ι Ω WT A) (hd : d.AxH 𝒜) (hs : d.S1)
    (eN : Fin (d.N + 1) ≃ Fin G.N) (eD : Fin d.del ≃ Fin G.del) (hD : d.D = WeightFamilies.dimY D j)
    (hinj : ∀ (u : WeightFamilies.Wt D j) (F : B.Cusp j u), (∀ Z, gF Z (X.inc u F) = 0) → F = 0)
    (hsplit : ∀ (Z : ι) (u : WeightFamilies.Wt D j) (g : B.Cusp j u), ∃ g' : B.Cusp j u,
      gF Z (X.inc u g') = gF Z (X.inc u g) ∧ ∀ Z', Z' ≠ Z → gF Z' (X.inc u g') = 0)
    (hB : ∀ Z, CurveLoc.BirAt X G.N G.w (gF Z)) (hCt : ∀ Z, CurveLoc.CountQAt X la G.N G.w (gF Z))
    (h0 : ∀ c, gF c (X.inc wL (G.w (eN (d.jc c)))) ≠ 0)
    (hx : ∀ c k, gF c (X.inc wL (G.w (eN ((d.jc c).succAbove k)))) =
      d.x c k * gF c (X.inc wL (G.w (eN (d.jc c)))))
    (ε : ∀ c, Ω c) (hε : ∀ c, ε c ≠ 0)
    (hb : ∀ k c, gF c (X.inc wF (G.th' (eD k))) =
      ratio (Ω := Ω c) (d.thp (hd.sel k) c) (hd.a4.choose c) * ε c)
    (fr : ∀ c, AddValuation (Ω c) (WithTop ℤ) → ℤ)
    (hord : ∀ c v, ((d.ord c v d.wF (hd.a4.choose c) : ℤ) : WithTop ℤ) = v (ε c) + (fr c v : ℤ))
    (hcurve : Q.InCurve)
    (hpt1 : ∀ ζ : PtsG G la, ∃ (U : Type) (_ : Field U) (ev : Rp X la G.N →+* U)
      (hu : IsUnit (ev (Formalism.MainNotions.Gaps.EtaleWeightGaps.sec X la G.w 0))),
      (∀ i : Fin (WeightFamilies.dimY D j), ev (Formalism.MainNotions.Gaps.EtaleWeightGaps.sec X la G.w i.succ) = 0) ∧
      ∀ (k : ℕ) (g : ↥(Vw X la G.N (addL (wt0 D j) wL k))), ev g = 0 →
        Formalism.MainNotions.Gaps.EtaleWeightGaps.ord (unifO X la G.N) ζ (toOsK X la G.w (fr0 X la G.w k g)) = ⊤)
    (hpt2 : ∀ ζ : PtsG G la, ∃ (Z : ι) (v : AddValuation (Ω Z) (WithTop ℤ)),
      (∀ k : ℕ, ∃ m : ℤ, ∀ F : B.Cusp j (addL (wt0 D j) wL k),
        Formalism.MainNotions.Gaps.EtaleWeightGaps.ord (unifO X la G.N) ζ (toOsK X la G.w (fr0 X la G.w k
          ⟨emb X la G.N (X.inc _ F), emb_mem_Vw X la G.N _ F⟩)) = v (gF Z (X.inc _ F)) + (m : ℤ)) ∧
      (gF Z (X.inc wF Q.g0) ≠ 0 → ((Q.c ζ : ℤ) : WithTop ℤ) = v (gF Z (X.inc wF Q.g0)) + (fr Z v : ℤ))) :
    Q.Ila ≤ (d.htOf hd hs).Ila la := by sorry
