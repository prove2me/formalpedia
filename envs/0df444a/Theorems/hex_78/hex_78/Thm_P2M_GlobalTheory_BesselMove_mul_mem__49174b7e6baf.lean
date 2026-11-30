-- Prove2me | Theorems.hex_78.hex_78.Thm_P2M_GlobalTheory_BesselMove_mul_mem__49174b7e6baf
-- name    : P2M_GlobalTheory_BesselMove_mul_mem__49174b7e6baf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:18:50.502392+00:00
-- url     : https://prove2.me/theorems/78782a03-e49b-543f-96cc-14cb52853fe5
-- title:
--   P2 M Global Theory Bessel Move mul mem  49174b7e6baf: P2 M Global Theory Bessel Move mul mem  49174b7e6baf
-- statement:
--   The P2 M Global Theory Bessel Move mul mem  49174b7e6baf construction uses the P2 M Global Theory Bessel Move mul mem  49174b7e6baf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TorusNormaliserBessel.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TorusNormaliserBessel.lean#L25-L26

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

theorem P2M_GlobalTheory_BesselMove_mul_mem__49174b7e6baf {g h : MM k r} (hg : g ∈ GG k r) (hh : h ∈ GG k r) : g * h ∈ GG k r := by sorry

alias «GlobalTheory».«BesselMove».«mul_mem'» := P2M_GlobalTheory_BesselMove_mul_mem__49174b7e6baf
