-- Prove2me | Theorems.hex_8b.hex_c2.Thm_GlobalTheory_CompHt_coordSubst_coordSubst
-- name    : GlobalTheory.CompHt.coordSubst_coordSubst
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:21:21.461976+00:00
-- url     : https://prove2.me/theorems/8bc20431-1dd7-5ad3-9537-748ee14b660e
-- title:
--   Comp Ht: coord Subst coord Subst
-- statement:
--   The Comp Ht construction uses the coord Subst coord Subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AevalEqZeroOfMemConeIdeal.lean#L112-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AevalEqZeroOfMemConeIdeal.lean#L112-L123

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
variable {K : Type} [Field K] {N N' : ℕ}

theorem GlobalTheory.CompHt.coordSubst_coordSubst {M : Matrix (Fin N) (Fin N') K} {P : Matrix (Fin N') (Fin N) K} (h : M * P = 1)
    (g : MvPolynomial (Fin N) K) : coordSubst M (coordSubst P g) = g := by sorry
