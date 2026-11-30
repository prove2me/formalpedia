-- Prove2me | Theorems.hex_53.hex_72.Thm_GlobalTheory_DualWeylDual_exists_smul_mem_of_le_locP
-- name    : GlobalTheory.DualWeylDual.exists_smul_mem_of_le_locP
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:55:38.117847+00:00
-- url     : https://prove2.me/theorems/53726c93-a6af-5bd7-b5f7-b996eb37e7b9
-- title:
--   Dual Weyl Dual: exists smul mem of le loc P
-- statement:
--   The Dual Weyl Dual construction uses the exists smul mem of le loc P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsSmulMemOfLeLocP.lean#L13-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsSmulMemOfLeLocP.lean#L13-L27

import Mathlib
import Definitions.hex_5d.hex_55.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUnitaryMulTriangular
import Definitions.hex_51.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSmulMemOfLeLocP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.DualWeyl MvPolynomial NumberField IsDedekindDomain
open Formalism.L2.DIV (colLat IsBasisAt dualFr)
open Formalism.HermitianLatticesTheory (localization₂)
open scoped Matrix
open GlobalTheory GlobalTheory.DualWeylDual
variable {K : Type} [Field K] {N : ℕ}

theorem GlobalTheory.DualWeylDual.exists_smul_mem_of_le_locP (w : HeightOneSpectrum (𝓞 K)) {M M' : Submodule (𝓞 K) (Fin N → K)}
    (hM : M.FG) (h : M ≤ localization₂ w.asIdeal M') : ∃ t ∈ w.asIdeal.primeCompl, ∀ x ∈ M, t • x ∈ M' := by sorry
