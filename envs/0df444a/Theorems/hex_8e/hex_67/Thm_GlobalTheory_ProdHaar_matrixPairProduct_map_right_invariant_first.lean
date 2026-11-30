-- Prove2me | Theorems.hex_8e.hex_67.Thm_GlobalTheory_ProdHaar_matrixPairProduct_map_right_invariant_first
-- name    : GlobalTheory.ProdHaar.matrixPairProduct_map_right_invariant_first
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:24:00.365131+00:00
-- url     : https://prove2.me/theorems/8e67a9f6-570b-5f69-a34c-c600cfb71938
-- title:
--   Prod Haar: matrix Pair Product map right invariant first
-- statement:
--   The Prod Haar construction uses the matrix Pair Product map right invariant first property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselSubgroupProductMeasureIsHaar.lean#L114-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselSubgroupProductMeasureIsHaar.lean#L114-L135

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_9f.hex_ed.Def_Formalism_PeriodIntegrals_QuotSetU
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_d2.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_UnitaryWeylCompact
import Definitions.hex_48.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EqSmulOfTwoSided
import Definitions.hex_2d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselSubgroupProductMeasureIsHaar
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.ProdHaar
open PI
variable {m : ℕ}

theorem GlobalTheory.ProdHaar.matrixPairProduct_map_right_invariant_first (μ ν : Measure (MtM m)) [SFinite ν] {a b : Matrix (Fin m) (Fin m) ℂ}
    (hab : a * b = 1) (ha : μ.map (rmulQ a) = μ)
    (hν : ν.map (fun x : MtM m => (fun i j => (b * Matrix.of x * a) i j : MtM m)) = ν) :
    ((μ.prod ν).map mulP).map (rmulQ a) = (μ.prod ν).map mulP := by sorry
