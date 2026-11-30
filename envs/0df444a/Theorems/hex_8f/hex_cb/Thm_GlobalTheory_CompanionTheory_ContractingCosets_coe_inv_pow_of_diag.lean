-- Prove2me | Theorems.hex_8f.hex_cb.Thm_GlobalTheory_CompanionTheory_ContractingCosets_coe_inv_pow_of_diag
-- name    : GlobalTheory.CompanionTheory.ContractingCosets.coe_inv_pow_of_diag
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:32:50.572138+00:00
-- url     : https://prove2.me/theorems/8fcb27d1-b043-554c-8e67-307e7472af11
-- title:
--   Contracting Cosets: coe inv pow of diag
-- statement:
--   The Contracting Cosets construction uses the coe inv pow of diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractingDoubleCosetMeasurable.lean#L48-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractingDoubleCosetMeasurable.lean#L48-L55

import Mathlib
import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_61.hex_69.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideSide
import Definitions.hex_68.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractingDoubleCosetMeasurable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContractingCosets
open ValuativeRel Matrix GroundTheory.Automorphic.GLnLocal
variable {k : Type} [Field k] [ValuativeRel k]

theorem GlobalTheory.CompanionTheory.ContractingCosets.coe_inv_pow_of_diag {N : ℕ} {δ : Fin N → k} (hδ : ∀ i, δ i ≠ 0) {a : GL (Fin N) k}
    (ha : (a : Matrix (Fin N) (Fin N) k) = diagonal δ) (r : ℕ) :
    (((a ^ r)⁻¹ : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) = diagonal fun i => (δ i)⁻¹ ^ r := by sorry
