-- Prove2me | Theorems.hex_99.hex_5c.Thm_GlobalTheory_T_partialColumnFourier_inversion_schwartzBruhat
-- name    : GlobalTheory.T.partialColumnFourier_inversion_schwartzBruhat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:12:52.40525+00:00
-- url     : https://prove2.me/theorems/995c82e4-3e80-5443-8b3d-9034289781ca
-- title:
--   T: partial Column Fourier inversion schwartz Bruhat
-- statement:
--   The T construction uses the partial Column Fourier inversion schwartz Bruhat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PartialColumnFourierInversionSchwartzBruhatStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PartialColumnFourierInversionSchwartzBruhatStatement.lean#L7-L8

import Mathlib
import Definitions.hex_b0.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PartialColumnFourierInversionSchwartzBruhat
import Mathlib
import Definitions.hex_8e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasurePreservingPiCurry
import Definitions.hex_2a.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PartialColumnFourierInversionSchwartzBruhatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.ColFourier
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.partialColumnFourier_inversion_schwartzBruhat : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (A C : Type) [Fintype A] [DecidableEq A] [DecidableEq C] (ψ : AddChar k Circle) (m : Measure k), HasConductor ψ 1 → IsUnitVol m → ∀ (P : Finset C), ∀ Ξ ∈ SB (Matrix A C k), fourierInt ψ⁻¹ m P (fourierInt ψ m P Ξ) = Ξ := by sorry
