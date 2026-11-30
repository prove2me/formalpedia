-- Prove2me | Theorems.hex_8b.hex_0a.Thm_Formalism_L2_SG_Pf_MeasInfW_transport
-- name    : Formalism.L2.SG.Pf.MeasInfW.transport
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:36:07.387125+00:00
-- url     : https://prove2.me/theorems/8b0aae6e-0705-5316-84ee-0a68a2097812
-- title:
--   Meas Inf W: transport
-- statement:
--   The Meas Inf W construction uses the transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InfiniteMeasureTransfer/MeasInfXferOf.lean#L56-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InfiniteMeasureTransfer/MeasInfXferOf.lean#L56-L103

import Mathlib
import Definitions.hex_3a.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_MeasInfCut
import Definitions.hex_fb.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HaarOn
import Definitions.hex_51.hex_0a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_MeasInfXferOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MeasInfW
variable (I : AutInst) {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]

theorem Formalism.L2.SG.Pf.MeasInfW.transport (E : I.Ginf ≃ₜ* H) (K : Subgroup H) (S : Set I.Ginf) (hS : ∀ s, E s ∈ K ↔ s ∈ S)
    (hcl : IsClosed S) (μ : Measure I.Ginf) (hμ : IsHaarOnSet I S μ) :
    ∃ ν : Measure K, ν.IsHaarMeasure ∧ Formalism.L2.SG.Measures.amb ν = μ.map E := by sorry
