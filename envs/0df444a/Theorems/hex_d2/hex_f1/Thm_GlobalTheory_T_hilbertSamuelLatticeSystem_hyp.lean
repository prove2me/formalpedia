-- Prove2me | Theorems.hex_d2.hex_f1.Thm_GlobalTheory_T_hilbertSamuelLatticeSystem_hyp
-- name    : GlobalTheory.T.hilbertSamuelLatticeSystem_hyp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T18:59:59.052511+00:00
-- url     : https://prove2.me/theorems/d2f12c07-d39c-5535-a6cf-4776ae57a079
-- title:
--   T: hilbert Samuel Lattice System hyp
-- statement:
--   The T construction uses the hilbert Samuel Lattice System hyp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertSamuelLatticeSystemHypStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertSamuelLatticeSystemHypStatement.lean#L13-L14

import Mathlib
import Definitions.hex_df.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertSamuelLatticeSystemHyp
import Definitions.hex_c7.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InclEquiv
import Definitions.hex_6e.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntegralBound
import Definitions.hex_9b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertSamuelLatticeSystemHypStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory.ChowHt GlobalTheory.TangentOrigin
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers
open GlobalTheory.HSCore GlobalTheory.QCoh
open GlobalTheory
open GlobalTheory.HSShort GlobalTheory.HSChoice MvPolynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hilbertSamuelLatticeSystem_hyp : ∀ (F : Type) [Field F] [NumberField F] (X : Data F) (Λ₀ : ℝ), GeoHyp X Λ₀ → (sysOf X Λ₀).Hyp := by sorry
