-- Prove2me | Theorems.hex_6e.hex_e4.Thm_UpperTheory_lattice_data_valuation_of_difference
-- name    : UpperTheory.lattice_data_valuation_of_difference
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:33:48.191474+00:00
-- url     : https://prove2.me/theorems/6ee4b3a0-708c-5f59-94bf-6b44546eb7bf
-- title:
--   Upper Theory: lattice data valuation of difference
-- statement:
--   The Upper Theory construction uses the lattice data valuation of difference property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LatticeDataValuationOfDifference.lean#L143-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LatticeDataValuationOfDifference.lean#L143-L203

import Definitions.hex_5f.hex_29.Def_Development_AutomorphicArithmetic_LocalEmbeddings_RootFrame
import Definitions.hex_95.hex_60.Def_Development_AutomorphicArithmetic_DivisorFrames_IntegralSpanMembershipOfEigen
import Definitions.hex_af.hex_73.Def_Development_AutomorphicArithmetic_DivisorFrames_LatticeDataGivesCutAndDual
import Definitions.hex_61.hex_d8.Def_Development_AutomorphicArithmetic_DivisorFrames_LatticeDataValuationOfDifference
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.LineNorm
open Formalism.MainNotions.DIV.Cons (intO)
open scoped TensorProduct Matrix
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.RootFrame

theorem UpperTheory.lattice_data_valuation_of_difference :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) [IsGalois ℚ E] (p : ℕ) [Fact p.Prime] (s : 𝓞 E →+* ↥(intO ℂ_[p])) (σ : 𝓞 E →+* ℂ_[p]), (∀ o, (s o : ℂ_[p]) = σ (H.bar o)) → ∀ (M N : ℕ) (a : Fin M → Dw.La) (T S : Fin N → Fin M → ↥(intO ℂ_[p])), GlobalTheory.FlatModel.LatData Dw s a T S → ∃ δ : ℂ_[p], δ ≠ 0 ∧ Real.log ‖δ‖ = -(vDiff E p * Real.log p) ∧ CutL Dw σ a (fun j m => (T j m : ℂ_[p])) δ := by sorry
