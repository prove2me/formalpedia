-- Prove2me | Theorems.hex_90.hex_21.Thm_GlobalTheory_ClsInt_sum_inv_card_stab
-- name    : GlobalTheory.ClsInt.sum_inv_card_stab
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:55:19.326231+00:00
-- url     : https://prove2.me/theorems/902162fb-4b03-5b40-a68b-61f7f6879cdd
-- title:
--   Cls Int: sum inv card stab
-- statement:
--   The Cls Int construction uses the sum inv card stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralEqClassSumOfLe.lean#L24-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralEqClassSumOfLe.lean#L24-L128

import Mathlib
import Definitions.hex_07.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralEqSumOfSurjective
import Definitions.hex_7f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicFormsFiniteStabilisers
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_90.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralEqClassSumOfLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ClsInt
variable {H Γ : Type} [Group H] [Group Γ] (ι : Γ →* H) (J J' : Subgroup H)

theorem GlobalTheory.ClsInt.sum_inv_card_stab (hle : J' ≤ J) (hN : J'.relIndex J ≠ 0) {Cl : Type} [Fintype Cl] (y : Cl → H)
    (hy : Bridge.IsReps ι J' y) (a : H) [Finite (Bridge.stab ι J a)] :
    ∑ k with (∃ γ, ∃ u ∈ J, y k = ι γ * a * u),
      ((J'.relIndex J : ℕ) : ℂ)⁻¹ * ((Nat.card (Bridge.stab ι J' (y k)) : ℕ) : ℂ)⁻¹ =
      ((Nat.card (Bridge.stab ι J a) : ℕ) : ℂ)⁻¹ := by sorry
