-- Prove2me | Theorems.hex_86.hex_90.Thm_GlobalTheory_PeriodOnStep_ipAt_sec
-- name    : GlobalTheory.PeriodOnStep.ipAt_sec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:31:17.990957+00:00
-- url     : https://prove2.me/theorems/8690e1b8-29d8-565f-b641-abdf6c09fc2a
-- title:
--   Period On Step: ip At sec
-- statement:
--   The Period On Step construction uses the ip At sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsFormsOfToH.lean#L132-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsFormsOfToH.lean#L132-L137

import Mathlib
import Definitions.hex_da.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsClassSumPairingFormsLat
import Definitions.hex_8d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HasRatBasisOfAct
import Definitions.hex_da.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFormsOfToH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PeriodOnStep
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.DivisionValues GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.PeriodClassSum
open scoped Matrix ComplexOrder
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable (S : CSD K) (v : InfinitePlace K)
variable (T : GSD K) (h : T.Ok) (hr : ∀ (g : T.G) i j, T.bV.repr (T.ρ g (T.bV j)) i ∈ cmMax K)
include hr

theorem GlobalTheory.PeriodOnStep.ipAt_sec (s : T.Sec) (φ : T.EqFun) : T.ipAt h v φ φ = letI := h.fintypeCl
    ∑ c, ((Nat.card (MulAction.stabilizer T.G (s.rep c)) : ℕ) : ℂ)⁻¹ *
      T.pairAt v ((φ : T.D → T.V) (s.rep c)) ((φ : T.D → T.V) (s.rep c)) := by sorry
