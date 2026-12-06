-- Prove2me | Theorems.hex_a0.hex_ea.Thm_GlobalTheory_LeviBlockExponentLocal_blockScalar_comm
-- name    : GlobalTheory.LeviBlockExponentLocal.blockScalar_comm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:52:56.769369+00:00
-- url     : https://prove2.me/theorems/a0eaf8a4-9513-5aa0-b4f2-3268c476f44b
-- title:
--   Levi Block Exponent Local: block Scalar comm
-- statement:
--   The Levi Block Exponent Local construction uses the block Scalar comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorOfCharCentral.lean#L82-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorOfCharCentral.lean#L82-L88

import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_16.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorOfCharCentral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
noncomputable section
open GlobalTheory.SmGL GlobalTheory.PRep
open GlobalTheory GlobalTheory.LeviBlockExponentLocal
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.LeviBlockExponentLocal.blockScalar_comm (N i : ℕ) (ϖ : kˣ) (y : Levi k (fun j : Fin (i + 2) => Fin (blockSizes₂ N i j))) :
    y * blockScalar₂ k N i ϖ = blockScalar₂ k N i ϖ * y := by sorry
