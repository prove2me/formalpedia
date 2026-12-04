-- Prove2me | Theorems.hex_7f.hex_18.Thm_GlobalTheory_CompHt_mem_coneIdeal_iff
-- name    : GlobalTheory.CompHt.mem_coneIdeal_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:21:19.685456+00:00
-- url     : https://prove2.me/theorems/7f18cbd9-4431-5786-9adf-79f56c71e185
-- title:
--   Comp Ht: mem cone Ideal iff
-- statement:
--   The Comp Ht construction uses the mem cone Ideal iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AevalEqZeroOfMemConeIdeal.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AevalEqZeroOfMemConeIdeal.lean#L51-L54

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

theorem GlobalTheory.CompHt.mem_coneIdeal_iff (y : Fin N → Ω) (g : MvPolynomial (Fin N) K) :
    g ∈ coneIdeal K y ↔ ∀ d, aeval y (homogeneousComponent d g) = 0 := by sorry
