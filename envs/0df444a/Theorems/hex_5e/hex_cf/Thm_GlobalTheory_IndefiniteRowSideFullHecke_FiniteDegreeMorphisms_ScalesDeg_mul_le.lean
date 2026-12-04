-- Prove2me | Theorems.hex_5e.hex_cf.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FiniteDegreeMorphisms_ScalesDeg_mul_le
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.FiniteDegreeMorphisms.ScalesDeg.mul_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:19:07.883959+00:00
-- url     : https://prove2.me/theorems/5ecfb98a-dac8-53b8-adf7-4be8337f52d8
-- title:
--   Scales Deg: mul le
-- statement:
--   The Scales Deg construction uses the mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/FiniteDegreeMorphisms.lean#L76-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/FiniteDegreeMorphisms.lean#L76-L82

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_e3.hex_46.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FiniteDegreeMorphisms
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh (IsFiniteQC)
open GlobalTheory.VB
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.FiniteDegreeMorphisms
open ProjSpace ProjCoh
variable {k : Type} [Field k] {C C' : Scheme.{0}} [Algebra k Γ(C, ⊤)] [IsIntegral C]
  [Algebra k Γ(C', ⊤)] [IsIntegral C']

theorem GlobalTheory.IndefiniteRowSideFullHecke.FiniteDegreeMorphisms.ScalesDeg.mul_le {π : C' ⟶ C} {m : ℕ} (h : ScalesDeg k π m) {E : C.Modules} {r : ℕ}
    (hE : IsVB E r) {P P' : ℤ} (hP : IsMaxSubDeg k E P)
    (hP' : IsMaxSubDeg k ((Scheme.Modules.pullback π).obj E) P') : m * P ≤ P' := by sorry
