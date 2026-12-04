-- Prove2me | Theorems.hex_57.hex_0e.Thm_GlobalTheory_BigInt_exists_unif
-- name    : GlobalTheory.BigInt.exists_unif
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:02:29.68608+00:00
-- url     : https://prove2.me/theorems/570e11c8-7a16-5e83-9de3-ede539b08a76
-- title:
--   Big Int: exists unif
-- statement:
--   The Big Int construction uses the exists unif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIntegersCompletion.lean#L175-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIntegersCompletion.lean#L175-L199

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

theorem GlobalTheory.BigInt.exists_unif (LL : FinExt l) :
    ∃ π ∈ LL.1 ⊔ MaximalUnramifiedExtension l, π ≠ 0 ∧ ‖π‖ < 1 ∧ ∀ y ∈ LL.1 ⊔ MaximalUnramifiedExtension l, ‖y‖ < 1 → ‖y‖ ≤ ‖π‖ := by sorry
