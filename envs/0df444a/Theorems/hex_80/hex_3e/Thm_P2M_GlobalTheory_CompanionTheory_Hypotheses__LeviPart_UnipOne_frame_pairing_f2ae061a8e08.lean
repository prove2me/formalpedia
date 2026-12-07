-- Prove2me | Theorems.hex_80.hex_3e.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UnipOne_frame_pairing_f2ae061a8e08
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UnipOne_frame_pairing_f2ae061a8e08
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:22:15.784135+00:00
-- url     : https://prove2.me/theorems/803e95c5-4b0c-59aa-9c01-f8d421d4dc1d
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part Unip One frame pairing f2ae061a8e08: P2 M Global Theory Companion Theory Hypotheses  Levi Part Unip One frame pairing f2ae061a8e08
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part Unip One frame pairing f2ae061a8e08 construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part Unip One frame pairing f2ae061a8e08 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AdaptedBasisConjugateZeroEntries.lean#L187-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AdaptedBasisConjugateZeroEntries.lean#L187-L209

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_a6.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MemUnipOfArchFrame
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_ee.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdaptedBasisConjugateZeroEntries
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UnipOne

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UnipOne_frame_pairing_f2ae061a8e08 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) {n r : ℕ} (J : Matrix (Fin n) (Fin n) E) (X Y : Matrix (Fin n) (Fin r) E)
    (hW : IsWittFrame σ J X Y) (C : GL (Fin n) E) (hC : GlobalTheory.BlockForms.IsAdapted σ J X Y C) (i : Fin r) (b : Fin n) :
    ((Formalism.UG.cT (σ : E →+* E) X * J) * C.1) i b = if b.val + i.val + 1 = n then 1 else 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«UnipOne».«frame_pairing» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UnipOne_frame_pairing_f2ae061a8e08
