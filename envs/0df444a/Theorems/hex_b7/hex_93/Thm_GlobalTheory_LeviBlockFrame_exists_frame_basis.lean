-- Prove2me | Theorems.hex_b7.hex_93.Thm_GlobalTheory_LeviBlockFrame_exists_frame_basis
-- name    : GlobalTheory.LeviBlockFrame.exists_frame_basis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:10:11.312113+00:00
-- url     : https://prove2.me/theorems/b793ec48-948e-506f-af93-56d78c757490
-- title:
--   Levi Block Frame: exists frame basis
-- statement:
--   The Levi Block Frame construction uses the exists frame basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalWittBasis.lean#L24-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalWittBasis.lean#L24-L119

import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_25.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockCentre
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_55.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalFieldNormValuation
import Definitions.hex_c4.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftInverseExtendsToGLStatement
import Definitions.hex_ec.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalEntriesUpperStatement
import Definitions.hex_24.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbSlotDiagonalStatement
import Definitions.hex_cf.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalMatrixActionColumnSpanStatement
import Definitions.hex_ec.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardParabolicColumnStableStatement
import Definitions.hex_bf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicColumnsLocalGLExtensionStatement
import Definitions.hex_8c.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CMColumnLocalGLStabilizerStatement
import Definitions.hex_88.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameLocalGLExtensionStatement
import Definitions.hex_f4.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalMatrixDiagonalColumnActionStatement
import Definitions.hex_24.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitIdeleAbsUniformizerStatement
import Definitions.hex_4d.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalWittBasis
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
open scoped TensorProduct
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.LeviBlockFrame

theorem GlobalTheory.LeviBlockFrame.exists_frame_basis : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
    IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J →
    ∀ (r : ℕ) (Xf Yf : Matrix (Fin n) (Fin r) E), IsWittFrame σ J Xf Yf →
    ∀ (v : HeightOneSpectrum (𝓞 F)) (t : E →ₐ[F] Fv F v), ∃ B : GL (Fin n) (Fv F v),
      (∀ (S : Finset (Fin r)), (∀ k ∈ S, ∀ i ≤ k, i ∈ S) → ∀ i ∈ S, ∀ (hi : i.val + 1 ≤ n),
        ∀ g ∈ GlobalTheory.SmGL.unipRad (Fv F v) (blockIndex hi), ∃ x : GLoc σ J v,
          IsCompAt σ J t B g x ∧ emb σ J v x ∈ GlobalTheory.StdPar.unip σ J Xf S) ∧
      (∀ (i : Fin r) (hi : i.val + 1 ≤ n) (ϖ : (Fv F v)ˣ), ∃ (x : GLoc σ J v) (e : (AF F ⊗[F] E)ˣ),
        IsCompAt σ J t B (GlobalTheory.SmGL.leviEmb (Fv F v) (blockIndex hi) (blockScalar₂ (Fv F v) n i ϖ)) x ∧
        GlobalTheory.LeviBlockRealization.IsBlockCentre σ J Xf Yf i e (emb σ J v x) ∧ (GlobalTheory.Doubling.absE F E e : ℝ) = nabs (Fv F v) ϖ) := by sorry
