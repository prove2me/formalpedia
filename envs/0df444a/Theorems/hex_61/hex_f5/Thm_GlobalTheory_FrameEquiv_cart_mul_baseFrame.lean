-- Prove2me | Theorems.hex_61.hex_f5.Thm_GlobalTheory_FrameEquiv_cart_mul_baseFrame
-- name    : GlobalTheory.FrameEquiv.cart_mul_baseFrame
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:16:45.57373+00:00
-- url     : https://prove2.me/theorems/61f56c14-f419-5b07-97ec-8ce39e98d1a9
-- title:
--   Frame Equiv: cart mul base Frame
-- statement:
--   The Frame Equiv construction uses the cart mul base Frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramNegTransposeDiag.lean#L73-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramNegTransposeDiag.lean#L73-L90

import Mathlib
import Definitions.hex_a7.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasWitness
import Definitions.hex_92.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramNegTransposeDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.FrameEquiv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FrameEquiv
open Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT

theorem GlobalTheory.FrameEquiv.cart_mul_baseFrame : ∀ (D : D7) (W : HSp D) (S : D.what₂.Tau → SPar) (M : Formalism.IndefR.Mult.DSModel W S) (x₀ : (D.host.E →+* ℂ) → Matrix (Fin W.rank) (Fin W.rank) ℂ), Formalism.IndefR.FWT.IsModelBaseFrameFamily M rfl x₀ → ∀ ρ, IsCartanInv (gramAt D W ρ) (Formalism.IndefR.Links.cart M ρ) ∧ ∀ X : Data D.host.E W.rank, ModelW W rfl X → IsOrthogonalFrame X x₀ → tauE D ρ ∈ X.Ψ → Formalism.IndefR.Links.cart M ρ * x₀ (tauE D ρ) = -(x₀ (tauE D ρ) * sgnM X) := by sorry
