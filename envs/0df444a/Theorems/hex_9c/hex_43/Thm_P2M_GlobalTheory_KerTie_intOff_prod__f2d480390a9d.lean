-- Prove2me | Theorems.hex_9c.hex_43.Thm_P2M_GlobalTheory_KerTie_intOff_prod__f2d480390a9d
-- name    : P2M_GlobalTheory_KerTie_intOff_prod__f2d480390a9d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:46:15.757665+00:00
-- url     : https://prove2.me/theorems/9c43bdae-862c-5aeb-9d2e-20294096eb05
-- title:
--   P2 M Global Theory Ker Tie int Off prod  f2d480390a9d: P2 M Global Theory Ker Tie int Off prod  f2d480390a9d
-- statement:
--   The P2 M Global Theory Ker Tie int Off prod  f2d480390a9d construction uses the P2 M Global Theory Ker Tie int Off prod  f2d480390a9d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsIntegralOffPrimesMatrixStepEntryData.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsIntegralOffPrimesMatrixStepEntryData.lean#L18-L20

import Mathlib
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_e8.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NatCastMemOfPrimeDvdAbsNorm
import Definitions.hex_21.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralAwayFromMovedLocalDatumStatement
import Definitions.hex_84.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnipotentLevelNilpotent
import Definitions.hex_6d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntOfHomAt
import Definitions.hex_d0.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepDatumBoundedAtTypePrime
import Definitions.hex_9c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntegralOffPrimesMatrixStepEntryData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.DIV Classical
open GlobalTheory GlobalTheory.KerTie

theorem P2M_GlobalTheory_KerTie_intOff_prod__f2d480390a9d {S : Finset ℕ} {κ : Type} (s : Finset κ) (f : κ → ℂ) (h : ∀ k ∈ s, IntOff S (f k)) :
    IntOff S (∏ k ∈ s, f k) := by sorry

alias «GlobalTheory».«KerTie».«intOff_prod'» := P2M_GlobalTheory_KerTie_intOff_prod__f2d480390a9d
