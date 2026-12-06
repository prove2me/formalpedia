-- Prove2me | Theorems.hex_d3.hex_b8.Thm_GlobalTheory_HoweGlobal_TensorMap_finite_nonint
-- name    : GlobalTheory.HoweGlobal.TensorMap.finite_nonint
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T20:15:25.891222+00:00
-- url     : https://prove2.me/theorems/d3b89835-ebdd-5684-9493-694eb443ba7c
-- title:
--   Tensor Map: finite nonint
-- statement:
--   The Tensor Map construction uses the finite nonint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsLinearTensorPolyVacuumPureTensors.lean#L21-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsLinearTensorPolyVacuumPureTensors.lean#L21-L29

import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_85.hex_91.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaSubSelf
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_ee.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AlgAtLeAlgD
import Definitions.hex_42.hex_66.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLinearTensorPolyVacuumPureTensors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HoweGlobal GlobalTheory.HoweGlobal.TensorMap
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.HoweGlobal.TensorMap.finite_nonint {κ : Type} [Finite κ] (x : κ → AF F) :
    {w : Pl F | ¬ ∀ i, evFin F w (x i) ∈ w.adicCompletionIntegers F}.Finite := by sorry
