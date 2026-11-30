-- Prove2me | Theorems.hex_66.hex_00.Thm_GlobalTheory_RatDiscrete_finite_inter
-- name    : GlobalTheory.RatDiscrete.finite_inter
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:40:21.857962+00:00
-- url     : https://prove2.me/theorems/66005354-fbe4-5ffe-86f5-8758e6984d70
-- title:
--   Rat Discrete: finite inter
-- statement:
--   The Rat Discrete construction uses the finite inter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RationalUnitaryPointsDiscreteFundamentalDomain.lean#L170-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RationalUnitaryPointsDiscreteFundamentalDomain.lean#L170-L187

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d5.hex_a1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AdelstabL
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_9d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitaryPointsDiscreteFundamentalDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
open Matrix Topology Filter
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.RatDiscrete
variable (I : AutInst)

theorem GlobalTheory.RatDiscrete.finite_inter {C : Set I.GA} (hC : IsCompact C) : (C ∩ I.GFset).Finite := by sorry
