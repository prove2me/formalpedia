-- Prove2me | Theorems.hex_4c.hex_aa.Thm_GlobalTheory_LeviBlockExponentLocal_blockScalar_mem_relParab
-- name    : GlobalTheory.LeviBlockExponentLocal.blockScalar_mem_relParab
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:51:34.017489+00:00
-- url     : https://prove2.me/theorems/4caaa545-a943-5083-a934-14381d7c1094
-- title:
--   Levi Block Exponent Local: block Scalar mem rel Parab
-- statement:
--   The Levi Block Exponent Local construction uses the block Scalar mem rel Parab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorOfCharCentral.lean#L90-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorOfCharCentral.lean#L90-L97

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

theorem GlobalTheory.LeviBlockExponentLocal.blockScalar_mem_relParab (N i : ℕ) (ϖ : kˣ) {β : Type} {c : Fin (i + 2) → β → Type} [LinearOrder β] [Fintype β]
    [∀ j r, Fintype (c j r)] [∀ j r, DecidableEq (c j r)]
    (g : ∀ j, (Σ r, c j r) ≃ Fin (blockSizes₂ N i j)) : blockScalar₂ k N i ϖ ∈ relParab k g := by sorry
