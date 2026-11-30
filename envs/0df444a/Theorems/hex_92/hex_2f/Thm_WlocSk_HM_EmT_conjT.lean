-- Prove2me | Theorems.hex_92.hex_2f.Thm_WlocSk_HM_EmT_conjT
-- name    : WlocSk.HM.EmT_conjT
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:22:19.751123+00:00
-- url     : https://prove2.me/theorems/922f16cd-ef05-5bd4-b9de-8e1c6c0fecf2
-- title:
--   HM: Em T conj T
-- statement:
--   The HM construction uses the Em T conj T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/NotMidCases.lean#L157-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/NotMidCases.lean#L157-L158

import Definitions.hex_a8.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_InstLocallyCompactSpace
import Definitions.hex_4a.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NotMidCases
import Theorems.hex_df.hex_b0.Thm_Formalism_FourierDecayAlt_P_B2x3_EmT_conjT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Topology
open scoped ComplexConjugate ENNReal NNReal
open WlocSk WlocSk.HM
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}

theorem WlocSk.HM.EmT_conjT : ((Em k r)ᵀ)ᴴ = Em k r := by sorry
