-- Prove2me | Theorems.hex_c1.hex_99.Thm_Formalism_L2_GlobalTheoryTheory_ConcNWeight_rangeW_of_sizes
-- name    : Formalism.L2.GlobalTheoryTheory.ConcNWeight.rangeW_of_sizes
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T17:42:10.641126+00:00
-- url     : https://prove2.me/theorems/c19978dd-df71-5d55-ad0f-b8e85c8a5929
-- title:
--   Conc NWeight: range W of sizes
-- statement:
--   The Conc NWeight construction uses the range W of sizes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ConcNWeight.lean#L221-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ConcNWeight.lean#L221-L236

import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_4a.hex_0a.Def_Formalism_PadicSubsetSums_StableGradedCounts_PropertyWOfEstimates
import Definitions.hex_e8.hex_f4.Def_Formalism_PadicSubsetSums_StableGradedCounts_LocalEstimateIVOfTypeSetWeight
import Definitions.hex_c8.hex_0c.Def_Formalism_LocalToGlobal_GlobalTheory_ConcNWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ConcNWeight
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Formalism.L2.GlobalTheoryTheory.ConcN
attribute [local instance] Formalism.L2.GlobalTheoryTheory.ConcNWeight.factG
attribute [local instance] Formalism.L2.GlobalTheoryTheory.ConcNWeight.neZeroG
variable {D : D7}

theorem Formalism.L2.GlobalTheoryTheory.ConcNWeight.rangeW_of_sizes {x ε Cs : ℝ} (h : SizesRec D x ε Cs) (hx : 3 / 2 ≤ x ^ ε) : RangeW D := by sorry
