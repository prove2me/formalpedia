-- Prove2me | Theorems.hex_70.hex_a3.Thm_GlobalTheory_MidJacquet_exists_subquotient_jacU_intertwining
-- name    : GlobalTheory.MidJacquet.exists_subquotient_jacU_intertwining
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:21:26.67148+00:00
-- url     : https://prove2.me/theorems/70a300d6-82ab-5a43-a9c4-3b18d7dc7d06
-- title:
--   Mid Jacquet: exists subquotient jac U intertwining
-- statement:
--   The Mid Jacquet construction uses the exists subquotient jac U intertwining property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSubquotientJacUIntertwining.lean#L92-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSubquotientJacUIntertwining.lean#L92-L184

import Mathlib
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_99.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsGenericIffIsGenericFor_8a4406ca3ef79c9c
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRankLeSkewSignature
import Definitions.hex_3b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSplitChartSplitChart
import Definitions.hex_ca.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTop
import Definitions.hex_77.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripSizesSum
import Definitions.hex_80.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSubquotientJacUIntertwining
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
  GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability GlobalTheory.CuspBlock GlobalTheory.LFun.SplitTie
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.MidJacquet

theorem GlobalTheory.MidJacquet.exists_subquotient_jacU_intertwining : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n l d : ℕ) (hld : l + d ≤ n) (V : Type) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin n) k) V), GlobalTheory.PRep.IsSmooth π →
    ∀ (m : ℕ) (U : Submodule ℂ (Fin m → V)),
      (∀ g : GL (Fin d) k, ∀ u ∈ U, (fun j => π (GlobalTheory.SmGL.leviEmb k (tripPlace hld) (midHom k l d n g)) (u j)) ∈ U) →
    ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (GL (Fin d) k) W) (Λ : (Fin m → V) →ₗ[ℂ] W),
      (∃ u ∈ U, Λ u ≠ 0) →
      (∀ g ∈ GlobalTheory.SmGL.unipRad k (tripPlace hld), ∀ u ∈ U, Λ (fun j => π g (u j)) = Λ u) →
      (∀ g : GL (Fin d) k, ∀ u ∈ U,
        Λ (fun j => π (GlobalTheory.SmGL.leviEmb k (tripPlace hld) (midHom k l d n g)) (u j)) = ρ g (Λ u)) →
      ∃ (W' : Type) (_ : AddCommGroup W') (_ : Module ℂ W') (Q : Representation ℂ (GL (Fin d) k) W'),
        IsSubquotient Q ((jacU (tripPlace hld) π).comp (midHom k l d n)) ∧ ∃ f : Q.IntertwiningMap ρ, f ≠ 0 := by sorry
