-- Prove2me | Theorems.hex_69.hex_77.Thm_Formalism_L2_SG_Pf_FormAllPf_integral_eq_of_inv
-- name    : Formalism.L2.SG.Pf.FormAllPf.integral_eq_of_inv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:05:08.825652+00:00
-- url     : https://prove2.me/theorems/6977c726-2ceb-5318-8f91-d3b526a6c92a
-- title:
--   Form All Pf: integral eq of inv
-- statement:
--   The Form All Pf construction uses the integral eq of inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/FormAll.lean#L75-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/FormAll.lean#L75-L92

import Mathlib
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_6b.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RankOneTensors
import Definitions.hex_68.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_FormAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FormAllPf
open MeasureTheory Set
open scoped ENNReal
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]

theorem Formalism.L2.SG.Pf.FormAllPf.integral_eq_of_inv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V] [CompleteSpace V] (μ μ' : Measure G) (R : Set G) (f : G → V) (hf : Measurable f)
    (hfi : ∀ r ∈ R, ∀ x, f (r * x) = f x)
    (hmeas : ∀ B, MeasurableSet B → (∀ r ∈ R, (fun x => r * x) ⁻¹' B = B) → μ B = μ' B) :
    ∫ x, f x ∂μ = ∫ x, f x ∂μ' := by sorry
