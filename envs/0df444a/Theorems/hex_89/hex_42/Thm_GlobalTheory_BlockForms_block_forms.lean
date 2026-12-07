-- Prove2me | Theorems.hex_89.hex_42.Thm_GlobalTheory_BlockForms_block_forms
-- name    : GlobalTheory.BlockForms.block_forms
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T17:06:14.788489+00:00
-- url     : https://prove2.me/theorems/8942d616-c1fe-5fee-a99c-43338092effc
-- title:
--   Block Forms: block forms
-- statement:
--   The Block Forms construction uses the block forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameLocalCompactUnitary.lean#L38-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameLocalCompactUnitary.lean#L38-L200

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_99.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsGenericIffIsGenericFor_8a4406ca3ef79c9c
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRankLeSkewSignature
import Definitions.hex_3b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSplitChartSplitChart
import Definitions.hex_ca.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTop
import Definitions.hex_77.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripSizesSum
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_dd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdaptedBasisWittFrame
import Definitions.hex_6e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockEmb
import Definitions.hex_d3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedBasisLocalBlockFormStatement
import Definitions.hex_2d.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplMapSplitProj
import Definitions.hex_26.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockEmbNormalises
import Definitions.hex_06.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxCompactBlockParabolicLeviStatement
import Definitions.hex_d2.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxCompactCuspRepBlockEmbeddingStatement
import Definitions.hex_e3.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAutLinTransl
import Definitions.hex_27.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalComponentConstantTermStatement
import Definitions.hex_db.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameLocalCompactUnitary
import Theorems.hex_ba.hex_15.Thm_GlobalTheory_AdelicU_splitPrime_under
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory GlobalTheory.BlockForms

theorem GlobalTheory.BlockForms.block_forms : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [IsTotallyComplex E] [Algebra F E]
    (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J →
    ∀ (r : ℕ) (Xf Yf : Matrix (Fin n) (Fin r) E), IsWittFrame σ J Xf Yf → GlobalTheory.Published.LanglandsLemmaUnitary →
    ∀ (v : HeightOneSpectrum (𝓞 F)) (t : E →ₐ[F] Fv F v), ∃ B : GL (Fin n) (Fv F v),
    ∀ (K : Subgroup (GAd σ J)), IsMaxCpt σ J K → ∀ (φ : GAd σ J → ℂ), IsAut σ J K φ →
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) (Fv F v)) V), IsSmooth π →
    ∀ (m : ℕ) (T : Fin m → V →ₗ[ℂ] (GAd σ J → ℂ)) (x : Fin m → V), (∀ j, IsIntertw σ J t B π (T j)) →
      φ = ∑ j, T j (x j) → ∀ (S : Finset (Fin r)) (φc : GAd σ J → ℂ), GlobalTheory.StdPar.IsCuspComp σ J Xf Yf S K φ φc → φc ≠ 0 →
      ∀ (l d : ℕ), 1 ≤ d → (∀ j : Fin r, l ≤ j.val → j.val + 1 < l + d → j ∉ S) → (∃ k ∈ S, k.val + 1 = l + d) →
        (l = 0 ∨ ∃ p ∈ S, p.val + 1 = l) →
        ∃ (hld : l + d ≤ n) (U : Submodule ℂ (Fin m → V)) (Λ : (Fin m → V) →ₗ[ℂ] GlobalTheory.CuspRep.Sm E d),
          (∀ g : GL (Fin d) (Fv F v), ∀ u ∈ U, (fun j => π (GlobalTheory.SmGL.leviEmb (Fv F v) (tripPlace hld) (midHom (Fv F v) l d n g)) (u j)) ∈ U) ∧
          (∃ u ∈ U, Λ u ≠ 0) ∧ (∀ u ∈ U, GlobalTheory.CuspRep.IsCuspForm (Λ u)) ∧
          (∀ g ∈ GlobalTheory.SmGL.unipRad (Fv F v) (tripPlace hld), ∀ u ∈ U, Λ (fun j => π g (u j)) = Λ u) ∧
          ∀ g : GL (Fin d) (Fv F v), ∀ u ∈ U,
            Λ (fun j => π (GlobalTheory.SmGL.leviEmb (Fv F v) (tripPlace hld) (midHom (Fv F v) l d n g)) (u j)) =
              GlobalTheory.CuspRep.finRep E d (GlobalTheory.CuspRep.locGL E d (splitPrime t) (glEquiv d (complEquiv t (splitPrime_under t)) g)) (Λ u) := by sorry
