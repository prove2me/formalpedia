-- Prove2me | Theorems.hex_89.hex_c9.Thm_GlobalTheory_Poinc_SFour_term_mem
-- name    : GlobalTheory.Poinc.SFour.term_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:52:01.753624+00:00
-- url     : https://prove2.me/theorems/89c9d63d-8ad3-5699-84f3-1197e8d7fbb9
-- title:
--   SFour: term mem
-- statement:
--   The SFour construction uses the term mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierTermSystemFourOfGaloisClassSums.lean#L36-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierTermSystemFourOfGaloisClassSums.lean#L36-L47

import Mathlib
import Definitions.hex_8f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMemberP
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_0c.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApproxOrbitSumsOfGaloisClassSums
import Definitions.hex_02.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApproxIntegralClosure
import Definitions.hex_bc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierTermSystemFourOfGaloisClassSums
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.SFour
variable {O : Type} [CommRing O] {bar : O → O} {q s : ℕ} {W : Matrix (Fin s) (Fin s) ℤ} {A : Type} [CommRing A]
  [IsLocalRing A]

theorem GlobalTheory.Poinc.SFour.term_mem (Φ : VPre bar q W A) (y : Φ.Y) (mu : Fin s → Φ.X y) (cc : Φ.Q) (j : ℕ)
    (hj : (j : ℤ) ≤ ∑ i, qW W (Φ.δ y i) mu) : Φ.term y mu cc ∈ maximalIdeal (Φ.V y) ^ j := by sorry
