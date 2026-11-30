-- Prove2me | Theorems.hex_9f.hex_ff.Thm_GlobalTheory_SerOSys_zIdem_mul_eq_zero
-- name    : GlobalTheory.SerOSys.zIdem_mul_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:44:14.587364+00:00
-- url     : https://prove2.me/theorems/9fff6298-d290-5943-9f52-175c38d7b460
-- title:
--   Ser OSys: z Idem mul eq zero
-- statement:
--   The Ser OSys construction uses the z Idem mul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsConstituentOfRepIsoLeft.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsConstituentOfRepIsoLeft.lean#L24-L25

import Definitions.hex_69.hex_67.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoeffZeroNeOfMonicIrr
import Definitions.hex_3a.hex_4f.Def_Formalism_PadicSubsetSums_CentralIdempotents_HCDisjointO
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Definitions.hex_38.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwoBlockEqZeroIff
import Mathlib
import Definitions.hex_5c.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SimpleRepCentralIdempotentIsCentralIdempotentStatement
import Definitions.hex_53.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SimpleRepCentralIdempotentMulEqZeroOfNeStatement
import Definitions.hex_0b.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RepIsoOfSimpleOfCentralIdempotentEqStatement
import Definitions.hex_36.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentsSimpleFDRepFiniteFinsumEqOneStatement
import Definitions.hex_c1.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasLabelTransportEquiv
import Definitions.hex_d3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemCharIdem
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockIdempotentFixedVector
import Definitions.hex_b1.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsConstituentOfRepIsoLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IrreducibleCountingLemmas.TYPES Formalism.L2.NT GlobalTheory.SerSys
open Polynomial CategoryTheory
noncomputable section
open GlobalTheory GlobalTheory.SerOSys

theorem GlobalTheory.SerOSys.zIdem_mul_eq_zero {Γ : Type} [Group Γ] [Fintype Γ] (τ τ' : FDRep ℂ Γ) (h : Simple τ) (h' : Simple τ')
    (hne : zIdem τ ≠ zIdem τ') : zIdem τ * zIdem τ' = 0 := by sorry
