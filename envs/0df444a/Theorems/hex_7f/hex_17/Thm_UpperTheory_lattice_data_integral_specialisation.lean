-- Prove2me | Theorems.hex_7f.hex_17.Thm_UpperTheory_lattice_data_integral_specialisation
-- name    : UpperTheory.lattice_data_integral_specialisation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:30:35.763752+00:00
-- url     : https://prove2.me/theorems/7f17543e-4ab6-56f0-8929-eaaefa90562e
-- title:
--   Upper Theory: lattice data integral specialisation
-- statement:
--   The Upper Theory construction uses the lattice data integral specialisation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LatticeDataIntegralSpecialisation.lean#L208-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LatticeDataIntegralSpecialisation.lean#L208-L224

import Definitions.hex_5f.hex_29.Def_Development_AutomorphicArithmetic_LocalEmbeddings_RootFrame
import Definitions.hex_a7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsIsComplEigenSubOfValuationRing
import Definitions.hex_0c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_DetCondTensorDefinite
import Definitions.hex_dc.hex_48.Def_Development_AutomorphicArithmetic_DivisorFrames_LatticeDataIntegralSpecialisation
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

theorem UpperTheory.lattice_data_integral_specialisation :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F] (σ : 𝓞 E →+* F), ∃ (M : ℕ) (a : Fin M → Dw.La) (T S : Fin (Dw.p + Dw.q) → Fin M → F), ∀ k : F →+* ℂ_[p], ∃ (s : 𝓞 E →+* ↥(intO ℂ_[p])) (T' S' : Fin (Dw.p + Dw.q) → Fin M → ↥(intO ℂ_[p])), (∀ o, (s o : ℂ_[p]) = k (σ o)) ∧ (∀ j m, (T' j m : ℂ_[p]) = k (T j m)) ∧ (∀ j m, (S' j m : ℂ_[p]) = k (S j m)) ∧ GlobalTheory.FlatModel.LatData Dw s a T' S' := by sorry
