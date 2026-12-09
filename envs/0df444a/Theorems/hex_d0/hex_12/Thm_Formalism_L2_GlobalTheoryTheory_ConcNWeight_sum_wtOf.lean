-- Prove2me | Theorems.hex_d0.hex_12.Thm_Formalism_L2_GlobalTheoryTheory_ConcNWeight_sum_wtOf
-- name    : Formalism.L2.GlobalTheoryTheory.ConcNWeight.sum_wtOf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T17:42:12.31494+00:00
-- url     : https://prove2.me/theorems/d0126850-f069-55a6-ba69-fa7a263c0ba3
-- title:
--   Conc NWeight: sum wt Of
-- statement:
--   The Conc NWeight construction uses the sum wt Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ConcNWeight.lean#L74-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ConcNWeight.lean#L74-L85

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

theorem Formalism.L2.GlobalTheoryTheory.ConcNWeight.sum_wtOf (k : Fin 2) (a : MonoidAlgebra ℂ (GL (Fin D.R.r) (ZMod (D.host.g k))))
    (ha : (a.coeff 1).re ≠ 0) :
    ∑ c : Fin D.R.r → ZMod (D.host.g k), wtOf D k a (Formalism.CyclotomicNorms.monicOf c) = 1 := by sorry
