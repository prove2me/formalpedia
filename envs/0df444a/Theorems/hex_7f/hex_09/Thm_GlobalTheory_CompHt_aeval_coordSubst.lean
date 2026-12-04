-- Prove2me | Theorems.hex_7f.hex_09.Thm_GlobalTheory_CompHt_aeval_coordSubst
-- name    : GlobalTheory.CompHt.aeval_coordSubst
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:21:47.056749+00:00
-- url     : https://prove2.me/theorems/7f09bd77-4331-5f8f-b86c-b1295aa8aae4
-- title:
--   Comp Ht: aeval coord Subst
-- statement:
--   The Comp Ht construction uses the aeval coord Subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AevalEqZeroOfMemConeIdeal.lean#L105-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AevalEqZeroOfMemConeIdeal.lean#L105-L110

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

theorem GlobalTheory.CompHt.aeval_coordSubst {Ω : Type} [CommRing Ω] [Algebra K Ω] (M : Matrix (Fin N) (Fin N') K) (y : Fin N → Ω)
    (g : MvPolynomial (Fin N') K) :
    aeval y (coordSubst M g) = aeval (fun k => ∑ j, algebraMap K Ω (M j k) * y j) g := by sorry
