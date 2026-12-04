-- Prove2me | Theorems.hex_94.hex_0a.Thm_GlobalTheory_SmoothUnitary_inner_map_map_of_norm
-- name    : GlobalTheory.SmoothUnitary.inner_map_map_of_norm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:50:14.51412+00:00
-- url     : https://prove2.me/theorems/940aa21a-af71-56ef-8ee5-c425fd616113
-- title:
--   Smooth Unitary: inner map map of norm
-- statement:
--   The Smooth Unitary construction uses the inner map map of norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryIrreducibleSmoothAdmissible.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryIrreducibleSmoothAdmissible.lean#L23-L25

import Mathlib
import Definitions.hex_9a.hex_ab.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsFactorisationCuspidal
import Definitions.hex_fa.hex_40.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_FlathTensorProduct
import Definitions.hex_96.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnitaryIrreducibleAdmissible
import Definitions.hex_19.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_DoubleCosetSetoidRelIffMem
import Definitions.hex_72.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryIrreducibleSmoothAdmissible
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField Filter GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AdelicU GlobalTheory.AutMult
open GlobalTheory.PRep (IsAdmissible fixed)
noncomputable section
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SmoothUnitary
open GlobalTheory.PRep
variable {G H : Type} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem GlobalTheory.SmoothUnitary.inner_map_map_of_norm {π : G →* (H →L[ℂ] H)} (hπ : ∀ g x, ‖π g x‖ = ‖x‖) (g : G) (x y : H) :
    ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ := by sorry
