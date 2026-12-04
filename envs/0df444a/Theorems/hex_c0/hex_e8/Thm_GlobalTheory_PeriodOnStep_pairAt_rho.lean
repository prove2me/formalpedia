-- Prove2me | Theorems.hex_c0.hex_e8.Thm_GlobalTheory_PeriodOnStep_pairAt_rho
-- name    : GlobalTheory.PeriodOnStep.pairAt_rho
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:11:15.4774+00:00
-- url     : https://prove2.me/theorems/c0e84536-6275-5b4e-bd24-8e0715e82b91
-- title:
--   Period On Step: pair At rho
-- statement:
--   The Period On Step construction uses the pair At rho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsFormsOfToH.lean#L111-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsFormsOfToH.lean#L111-L128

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
include h hr

theorem GlobalTheory.PeriodOnStep.pairAt_rho (g : T.G) (x : T.V) : T.pairAt v (T.ρ g x) (T.ρ g x) = T.pairAt v x x := by sorry
