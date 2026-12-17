-- Prove2me | Theorems.hex_5b.hex_6f.Thm_GlobalTheory_Mean4O_CombGen_div_prod_eq
-- name    : GlobalTheory.Mean4O.CombGen.div_prod_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:19:54.156653+00:00
-- url     : https://prove2.me/theorems/5b6ffcc4-9ecf-5926-a714-68943bad4490
-- title:
--   Comb Gen: div prod eq
-- statement:
--   The Comb Gen construction uses the div prod eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogAdelicMetricDivisorRelation.lean#L70-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogAdelicMetricDivisorRelation.lean#L70-L83

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_44.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMetricOnLineGram
import Definitions.hex_08.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAdelicMetricDivisorRelation
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.Mean4O
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.CombGen
variable {F : Type} [Field F] [NumberField F] {Y : Var F}

theorem GlobalTheory.Mean4O.CombGen.div_prod_eq {ι : Type} [Fintype ι] (q : ℕ) (b : ι → ℤ) (fM gM : Y.Fn) (f g : ι → Y.Fn) (hgM : gM ≠ 0)
    (hg : ∀ i, g i ≠ 0) :
    fM ^ q / ∏ i, f i ^ b i = (gM ^ q / ∏ i, g i ^ b i) * (fM * gM⁻¹) ^ q / ∏ i, (f i * (g i)⁻¹) ^ b i := by sorry
