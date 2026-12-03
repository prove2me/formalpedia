-- Prove2me | Theorems.hex_cb.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_Num_Swap_arList_swap_map
-- name    : GlobalTheory.CompanionTheory.Ar.Num.Swap.arList_swap_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:55:01.263165+00:00
-- url     : https://prove2.me/theorems/cb96a6d4-6f7f-5bbe-9639-ed5a6bbd7d6f
-- title:
--   Swap: ar List swap map
-- statement:
--   The Swap construction uses the ar List swap map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/ArMonoEqRelinedIsometricVert.lean#L49-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/ArMonoEqRelinedIsometricVert.lean#L49-L81

import Mathlib
import Definitions.hex_db.hex_23.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TowerOrigin
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_42.hex_ab.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SplitComps
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_0f.hex_31.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArMonoReline
import Definitions.hex_4e.hex_df.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsometricVerticalIntersectionEqStatement
import Definitions.hex_43.hex_31.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_MassFormulaConjugationAction
import Definitions.hex_df.hex_98.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArMonoEqRelinedIsometricVert
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open MvPolynomial Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm blockFnField)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter (pullHerm)
open GlobalTheory.CompanionTheory.Ar.Num
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.Swap
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem GlobalTheory.CompanionTheory.Ar.Num.Swap.arList_swap_map {J : Type} {P : Ideal (MvPolynomial (Σ k, ι k) ℤ)}
    {I : Ideal (MvPolynomial (Σ k, ι k) ℤ) → (n : ℕ) → (Fin n → HermLine ι) → ℝ}
    (hI : IsIntersectionFamily I) (T : LocPair ι ℤ Unit)
    (hT : T.IsVertOff P ∅) {A A' : HermLine ι} (hA : IsSmoothHerm A) (hA' : IsSmoothHerm A')
    (hiso : T.IsIsometric P (fun _ => A) (fun _ => A')) (F G : J → HermLine ι)
    (hF : ∀ j, IsSmoothHerm (F j)) (hG : ∀ j, IsSmoothHerm (G j))
    (hFG : ∀ j, F j = G j ∨ (F j = A ∧ G j = A')) (l : List J) :
    ∀ (pre : List (HermLine ι)), (∀ b ∈ pre, IsSmoothHerm b) →
      IsArithVar P (pre.length + l.length) →
      arList I P (pre ++ l.map F) = arList I P (pre ++ l.map G) := by sorry
