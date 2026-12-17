-- Prove2me | Theorems.hex_6f.hex_c0.Thm_UpperTheory_weil_pairing_labels_torsion_points
-- name    : UpperTheory.weil_pairing_labels_torsion_points
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:32:18.619675+00:00
-- url     : https://prove2.me/theorems/6fc0a83c-4aea-5d64-a148-17bf6e51f85f
-- title:
--   Upper Theory: weil pairing labels torsion points
-- statement:
--   The Upper Theory construction uses the weil pairing labels torsion points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/WeilPairingLabelsTorsionPoints.lean#L42-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/WeilPairingLabelsTorsionPoints.lean#L42-L70

import Definitions.hex_5f.hex_29.Def_Development_AutomorphicArithmetic_LocalEmbeddings_RootFrame
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_7a.hex_78.Def_Development_AutomorphicArithmetic_DivisorFrames_WeilPairingLabelsTorsionPoints
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open ReciprocityTheory.ChartRestriction.G.Pdiv GlobalTheory.HTLat GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.FlatModel GlobalTheory.RootFrame
open scoped NNReal
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete

theorem UpperTheory.weil_pairing_labels_torsion_points :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (p : ℕ) [Fact p.Prime] (n : ℕ) [StarRing (𝓞 E)] (P : PtP E p) (lb : Dw.La → GlobalTheory.ChTor.Pts P.A.A) (ζ : ℂ_[p]ˣ), 1 ≤ n → IsPrimitiveRoot ζ (p ^ n) → (∀ a b, lb (a + b) = lb a * lb b) → (∀ (o : 𝓞 E) a, lb (o • a) = lb a ≫ P.oA.act o) → (∀ σ : GlobalTheory.ChTor.Pts P.A.A, σ ^ (p ^ n) = 1 ↔ ∃ a, lb a = σ) → (∀ a b, weil P.A (p ^ n) (lb a) (lb b) = ζ ^ Dw.EF a b) → ∃ (f : Dw.La →+ P.T) (u : ℤ_[p]), (∀ a, (f a).lev n = lb a) ∧ (∀ (o : 𝓞 E) a, f (o • a) = P.actT o (f a)) ∧ IsUnit u ∧ ∀ a b, (p : ℤ_[p]) ^ n ∣ pairT P.A P.eps (f a) (f b) - u * (Dw.EF a b : ℤ_[p]) := by sorry
