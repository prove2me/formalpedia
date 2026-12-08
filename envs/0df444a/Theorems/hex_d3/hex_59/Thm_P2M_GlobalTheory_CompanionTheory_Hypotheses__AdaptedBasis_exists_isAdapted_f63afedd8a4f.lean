-- Prove2me | Theorems.hex_d3.hex_59.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__AdaptedBasis_exists_isAdapted_f63afedd8a4f
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__AdaptedBasis_exists_isAdapted_f63afedd8a4f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T21:31:00.698196+00:00
-- url     : https://prove2.me/theorems/d3597de6-875d-5e8f-8811-2c2f8c20adc0
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Adapted Basis exists is Adapted f63afedd8a4f: P2 M Global Theory Companion Theory Hypotheses  Adapted Basis exists is Adapted f63afedd8a4f
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Adapted Basis exists is Adapted f63afedd8a4f construction uses the P2 M Global Theory Companion Theory Hypotheses  Adapted Basis exists is Adapted f63afedd8a4f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/OrthogonalSubspaceWittFrameExtension.lean#L133-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/OrthogonalSubspaceWittFrameExtension.lean#L133-L143

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_3c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameConjugateGramInv
import Definitions.hex_c2.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_OrthogonalSubspaceWittFrameExtension
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.AdaptedBasis

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__AdaptedBasis_exists_isAdapted_f63afedd8a4f : ∀ (D : D7) (V : HSp D) (m : ℕ) (X Y : Matrix (Fin V.rank) (Fin m) D.host.E),
    IsWittFrame D.sp.cm.sig V.gram X Y → ∃ C : GL (Fin V.rank) D.host.E, GlobalTheory.BlockForms.IsAdapted D.sp.cm.sig V.gram X Y C := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«AdaptedBasis».«exists_isAdapted» := P2M_GlobalTheory_CompanionTheory_Hypotheses__AdaptedBasis_exists_isAdapted_f63afedd8a4f
