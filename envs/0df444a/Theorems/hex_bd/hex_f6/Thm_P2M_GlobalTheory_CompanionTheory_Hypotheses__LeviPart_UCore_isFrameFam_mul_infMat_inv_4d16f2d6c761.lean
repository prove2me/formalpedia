-- Prove2me | Theorems.hex_bd.hex_f6.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_isFrameFam_mul_infMat_inv_4d16f2d6c761
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_isFrameFam_mul_infMat_inv_4d16f2d6c761
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:01:47.627271+00:00
-- url     : https://prove2.me/theorems/bdf6c829-32ca-5dc7-a269-07a49f56da31
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore is Frame Fam mul inf Mat inv 4d16f2d6c761: P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore is Frame Fam mul inf Mat inv
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore is Frame Fam mul inf Mat inv 4d16f2d6c761 construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore is Frame Fam mul inf Mat inv 4d16f2d6c761 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LanglandsDecompositionUnipotentLevi.lean#L15-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LanglandsDecompositionUnipotentLevi.lean#L15-L36

import Mathlib
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
import Definitions.hex_d8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StabiliserEqCentraliserCartan
import Definitions.hex_63.hex_39.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCB
import Definitions.hex_7c.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsDecompositionUnipotentLevi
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_isFrameFam_mul_infMat_inv_4d16f2d6c761 : ∀ (D : D7) (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)), IsInfFam θ →
    ∀ (V : HSp D) (ε : D.what₂.Tau → Fin V.rank → Bool) (fr : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ),
      IsFrameFam V ε fr → ∀ b : GA D V,
        IsFrameFam V ε (fun τ => fr τ * (infMat D.sp.cm.sig V.gram (θ τ) b)⁻¹) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«UCore».«isFrameFam_mul_infMat_inv» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_isFrameFam_mul_infMat_inv_4d16f2d6c761
