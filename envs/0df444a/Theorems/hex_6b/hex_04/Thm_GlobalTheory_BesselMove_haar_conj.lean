-- Prove2me | Theorems.hex_6b.hex_04.Thm_GlobalTheory_BesselMove_haar_conj
-- name    : GlobalTheory.BesselMove.haar_conj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:19:18.752062+00:00
-- url     : https://prove2.me/theorems/6b0453ce-ba18-5cfc-bb7b-17ad7ba9f946
-- title:
--   Bessel Move: haar conj
-- statement:
--   The Bessel Move construction uses the haar conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TorusNormaliserBessel.lean#L199-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TorusNormaliserBessel.lean#L199-L218

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_ab.hex_23.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmoothMapsClosure
import Definitions.hex_8f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UnitaryGroupMatGroupUnimodular
import Definitions.hex_9f.hex_ed.Def_Formalism_PeriodIntegrals_QuotSetU
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_aa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TorusNormaliserBessel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.BesselMove
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem GlobalTheory.BesselMove.haar_conj {t : MM k r} (ht : t ∈ GG k r) {S : Set (MM k r)} (hN : ∀ n, n ∈ S ↔ t * n * t⁻¹ ∈ S)
    {μ : Measure (Mt k r)} (hμ : PI.BesselPeriodGGP.IsHaarOn S μ) :
    PI.BesselPeriodGGP.IsHaarOn S (μ.map (conjE ht)) := by sorry
