-- Prove2me | Theorems.hex_cf.hex_66.Thm_GlobalTheory_CompHt_mem_coneIdeal_of_isHomogeneous
-- name    : GlobalTheory.CompHt.mem_coneIdeal_of_isHomogeneous
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:21:15.386769+00:00
-- url     : https://prove2.me/theorems/cf664c2c-db5f-5023-9ba2-800b4d91ebe4
-- title:
--   Comp Ht: mem cone Ideal of is Homogeneous
-- statement:
--   The Comp Ht construction uses the mem cone Ideal of is Homogeneous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AevalEqZeroOfMemConeIdeal.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AevalEqZeroOfMemConeIdeal.lean#L36-L39

import Mathlib
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_e1.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IrreducibleOfIrreducibleMap
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinSubstLinSubst
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompHt
open MvPolynomial NumberField Module Filter Topology GlobalTheory.ChowHt
open scoped ENNReal
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {N : ℕ}

theorem GlobalTheory.CompHt.mem_coneIdeal_of_isHomogeneous (y : Fin N → Ω) {d : ℕ} {g : MvPolynomial (Fin N) K}
    (hg : g.IsHomogeneous d) : g ∈ coneIdeal K y ↔ aeval y g = 0 := by sorry
