-- Prove2me | Theorems.hex_4d.hex_ca.Thm_GlobalTheory_BigInt_exists_pow_norm
-- name    : GlobalTheory.BigInt.exists_pow_norm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:02:19.327247+00:00
-- url     : https://prove2.me/theorems/4dca5101-2217-57b3-b5a7-0c90e024c472
-- title:
--   Big Int: exists pow norm
-- statement:
--   The Big Int construction uses the exists pow norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIntegersCompletion.lean#L140-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIntegersCompletion.lean#L140-L173

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_bf.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormEqZpowOfMemMaxUnramifiedSubfield
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResEqIff
import Definitions.hex_6c.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormPowSubPowLe
import Definitions.hex_f8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntegersCompletion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.MemN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
noncomputable section
open GlobalTheory GlobalTheory.BigInt
variable {l : ℕ} [Fact l.Prime]
open Loc

theorem GlobalTheory.BigInt.exists_pow_norm (LL : FinExt l) :
    ∃ d : ℕ, 0 < d ∧ ∀ y ∈ LL.1 ⊔ MaximalUnramifiedExtension l, y ≠ 0 → ∃ n : ℤ, ‖y‖ ^ d = (l : ℝ) ^ n := by sorry
