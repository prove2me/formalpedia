-- Prove2me | Theorems.hex_c3.hex_2b.Thm_Formalism_BranchingDeterminantCap_chain_weights
-- name    : Formalism.BranchingDeterminantCap.chain_weights
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:26:07.794372+00:00
-- url     : https://prove2.me/theorems/c32b925d-93bb-42d9-ac0c-9ac3f64bc316
-- title:
--   Branching Determinant Cap: chain weights
-- statement:
--   The Branching Determinant Cap construction uses the chain weights property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/BranchSandwichDivisors/BranchIsometryProofs/GlobalBoundRefinements.lean#L155-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/BranchSandwichDivisors/BranchIsometryProofs/GlobalBoundRefinements.lean#L155-L173

import Definitions.hex_9d.hex_33.Def_Formalism_BranchSandwichDivisors_DualLevelType
import Definitions.hex_f6.hex_af.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_TheoremDivIneq
import Definitions.hex_b5.hex_e2.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_TransferMean
import Definitions.hex_5d.hex_7f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_StepDiii
import Definitions.hex_07.hex_41.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Transfer
import Definitions.hex_b2.hex_dd.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_MapScale
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_14.hex_2a.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Numeric
import Definitions.hex_c1.hex_05.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Interlace
import Definitions.hex_9b.hex_38.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_GoodDual
import Definitions.hex_65.hex_4d.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_GlobalBoundRefinements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.BranchingDeterminantCap

theorem Formalism.BranchingDeterminantCap.chain_weights : ChainWeights := by sorry
