-- Prove2me | Theorems.hex_cc.hex_f8.Thm_GlobalTheory_SplitFrameAction_conj_diag_update
-- name    : GlobalTheory.SplitFrameAction.conj_diag_update
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:56:53.71324+00:00
-- url     : https://prove2.me/theorems/ccf8be71-3d2b-56fe-b1bc-7053c88bb835
-- title:
--   Split Frame Action: conj diag update
-- statement:
--   The Split Frame Action construction uses the conj diag update property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameLocalGLExtension.lean#L17-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameLocalGLExtension.lean#L17-L31

import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_25.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockCentre
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_55.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalFieldNormValuation
import Definitions.hex_eb.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameLocalGLExtension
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
open GlobalTheory GlobalTheory.SplitFrameAction
variable {K : Type} [Field K] {n : ℕ}

theorem GlobalTheory.SplitFrameAction.conj_diag_update (B D : GL (Fin n) K) (k : Fin n) (ϖ : K)
    (hD : D.1 = diagonal (Function.update 1 k ϖ)) :
    (B * D * B⁻¹).1 = 1 + (ϖ - 1) • vecMulVec (fun a => B.1 a k) (fun c => (B⁻¹).1 k c) := by sorry
