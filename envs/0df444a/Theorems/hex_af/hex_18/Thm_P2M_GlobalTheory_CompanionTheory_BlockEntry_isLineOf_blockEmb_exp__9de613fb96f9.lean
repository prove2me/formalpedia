-- Prove2me | Theorems.hex_af.hex_18.Thm_P2M_GlobalTheory_CompanionTheory_BlockEntry_isLineOf_blockEmb_exp__9de613fb96f9
-- name    : P2M_GlobalTheory_CompanionTheory_BlockEntry_isLineOf_blockEmb_exp__9de613fb96f9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:19:14.575485+00:00
-- url     : https://prove2.me/theorems/af18ae53-9e06-56bd-a8b8-6d99522711c4
-- title:
--   P2 M Global Theory Companion Theory Block Entry is Line Of block Emb exp  9de613fb96f9: P2 M Global Theory Companion Theory Block Entry is Line Of block Emb exp  9de613fb96f9
-- statement:
--   The P2 M Global Theory Companion Theory Block Entry is Line Of block Emb exp  9de613fb96f9 construction uses the P2 M Global Theory Companion Theory Block Entry is Line Of block Emb exp  9de613fb96f9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ArchMatBlockEmbInfGL.lean#L206-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ArchMatBlockEmbInfGL.lean#L206-L266

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_44.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LeviBlockCentreFinite_d841507d59ef167d
import Definitions.hex_33.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFiniteIdem
import Definitions.hex_80.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpGLiAddSmul
import Definitions.hex_35.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockEmbeddingArchimedeanComponents
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_d8.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DetALeviTorus_8fac101de53ce0a1
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_c8.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ArchMatBlockEmbInfGL
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.LeviHC
open Formalism.UG (cT)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BlockEntry
open GlobalTheory.CuspRep (Cinf coord atEmb expGLi infGL)

theorem P2M_GlobalTheory_CompanionTheory_BlockEntry_isLineOf_blockEmb_exp__9de613fb96f9 : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [IsTotallyComplex E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (r : ℕ) (X Y : Matrix (Fin n) (Fin r) E), IsWittFrame σ J X Y → ∀ (l d : ℕ) (h : l + d ≤ r) (ι : GlobalTheory.CuspRep.GA E d →* GAd σ J), GlobalTheory.BlockForms.IsBlockEmb σ J X Y h ι → ∀ (w : InfinitePlace F) (τ : EmbOver E w) (B : Matrix (Fin d) (Fin d) ℂ),
 IsLineOf σ J τ ((GlobalTheory.BlockForms.blkCols h X).map τ.1 * B * (((GlobalTheory.BlockForms.blkCols h Y).map τ.1)ᴴ * J.map τ.1) - (GlobalTheory.BlockForms.blkCols h Y).map τ.1 * Bᴴ * (((GlobalTheory.BlockForms.blkCols h X).map τ.1)ᴴ * J.map τ.1))
  fun t : ℝ => ι (GlobalTheory.CuspRep.infGL E d (GlobalTheory.CuspRep.expGLi d (t • B.map (GlobalTheory.CuspRep.atEmb τ.1)))) := by sorry

alias «GlobalTheory».«CompanionTheory».«BlockEntry».«isLineOf_blockEmb_exp'» := P2M_GlobalTheory_CompanionTheory_BlockEntry_isLineOf_blockEmb_exp__9de613fb96f9
