-- Prove2me | Theorems.hex_cf.hex_df.Thm_GlobalTheory_T_fifteen_not_mem_and_delta_inertia_order_divides_fifteen_pow
-- name    : GlobalTheory.T.fifteen_not_mem_and_delta_inertia_order_divides_fifteen_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:38:43.136628+00:00
-- url     : https://prove2.me/theorems/cfdf6a34-43e1-5883-8e34-de63cf6a2462
-- title:
--   T: fifteen not mem and delta inertia order divides fifteen pow
-- statement:
--   The T construction uses the fifteen not mem and delta inertia order divides fifteen pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FifteenNotMemAndDeltaInertiaOrderDividesFifteenPStatement.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FifteenNotMemAndDeltaInertiaOrderDividesFifteenPStatement.lean#L10-L13

import Mathlib
import Definitions.hex_ff.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FifteenNotMemAndDeltaInertiaOrderDividesFifteenP
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_e8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalForms
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevelStatement
import Definitions.hex_12.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfNotIsConjPl
import Definitions.hex_38.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FifteenNotMemAndDeltaInertiaOrderDividesFifteenPStatement
import Theorems.hex_80.hex_9d.Thm_Formalism_L2_Host_NGalChrTied_delta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fifteen_not_mem_and_delta_inertia_order_divides_fifteen_pow : ∀ (D : D7) (T : TwR D.LL0 D.nd) (i : T.Tw) (P : PlE D.host), P ∈ T.pD i →
    ((15 : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal ∧ ∀ A : ValuationSubring D.nd.Om, IsPlaceOver A P → ∀ σ ∈ Ine (F := D.host.E) A,
      ∃ N : ℕ, T.delta i σ ^ (15 ^ N) = 1 := by sorry
