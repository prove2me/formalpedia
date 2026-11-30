-- Prove2me | Theorems.hex_6f.hex_a4.Thm_GlobalTheory_SerOSys_zIdem_mul_eq_zero_of_ne
-- name    : GlobalTheory.SerOSys.zIdem_mul_eq_zero_of_ne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:54:42.664164+00:00
-- url     : https://prove2.me/theorems/6fa4975d-1a59-567a-a28c-05a387654d98
-- title:
--   Ser OSys: z Idem mul eq zero of ne
-- statement:
--   The Ser OSys construction uses the z Idem mul eq zero of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SimpleRepCentralIdempotentMulEqZeroOfNe.lean#L65-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SimpleRepCentralIdempotentMulEqZeroOfNe.lean#L65-L73

import Definitions.hex_69.hex_67.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoeffZeroNeOfMonicIrr
import Definitions.hex_3a.hex_4f.Def_Formalism_PadicSubsetSums_CentralIdempotents_HCDisjointO
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Definitions.hex_38.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwoBlockEqZeroIff
import Definitions.hex_e2.hex_5e.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRCentralIdemOrthogonal
import Definitions.hex_8c.hex_ef.Def_Formalism_PadicSubsetSums_CentralIdempotents_GaloisConjCentralIdempotent
import Definitions.hex_0b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SimpleRepCentralIdempotentMulEqZeroOfNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IrreducibleCountingLemmas.TYPES Formalism.L2.NT GlobalTheory.SerOSys
open Polynomial CategoryTheory
noncomputable section
open GlobalTheory GlobalTheory.SerOSys

theorem GlobalTheory.SerOSys.zIdem_mul_eq_zero_of_ne : ∀ {Γ : Type} [Group Γ] [Fintype Γ] (τ τ' : FDRep ℂ Γ),
    Simple τ → Simple τ' → zIdem τ ≠ zIdem τ' → zIdem τ * zIdem τ' = 0 := by sorry
