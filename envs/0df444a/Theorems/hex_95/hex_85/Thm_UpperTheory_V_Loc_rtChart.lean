-- Prove2me | Theorems.hex_95.hex_85.Thm_UpperTheory_V_Loc_rtChart
-- name    : UpperTheory.V.Loc.rtChart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:37:01.7209+00:00
-- url     : https://prove2.me/theorems/9585f194-3e21-55b7-95c4-8d22460db1e2
-- title:
--   Loc: rt Chart
-- statement:
--   The Loc construction uses the rt Chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/RtChart.lean#L41-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/RtChart.lean#L41-L74

import Definitions.hex_28.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsInertiaInfiniteCyclotomic
import Definitions.hex_33.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_KisinCrTrivial
import Definitions.hex_ba.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_RtCompl
import Definitions.hex_ec.hex_5d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TorAut
import Definitions.hex_b1.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ChartCount
import Definitions.hex_0a.hex_6a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ChartChange
import Definitions.hex_9b.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ChartGraded
import Definitions.hex_a9.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ChartSpan
import Definitions.hex_31.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoSqz
import Definitions.hex_1c.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_RtChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.Published IsLocalRing Polynomial

theorem UpperTheory.V.Loc.rtChart :
    LocalPublishedTheorems → ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] [IsAdicComplete (maximalIdeal O) O] (D : Dat3 l O) (U : D.Univ) (E : Type) [Field E] [Algebra ℚ_[l] E] [Module.Finite ℚ_[l] E] [Algebra O E] [Algebra ℤ_[l] E] [IsScalarTower ℤ_[l] O E] [IsScalarTower ℤ_[l] ℚ_[l] E] [IsFractionRing O E] (x : U.R →ₐ[O] O), IsBase D.η D.Ψ U.r.hom x → ∃ (w : Fin 12 → ℤ) (φ : U.R →ₐ[O] MvPowerSeries (Fin 12) E), UpperTheory.V.Loc.IsCompl (D.It U) x φ ∧ (∀ j, Nat.card {i // w i = j} = locDims j) ∧ ∀ g a b, φ ((U.r.hom g).mat a b) ∈ wtPart E w (wt a b) := by sorry
