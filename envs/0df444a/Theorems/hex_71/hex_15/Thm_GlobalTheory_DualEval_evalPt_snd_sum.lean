-- Prove2me | Theorems.hex_71.hex_15.Thm_GlobalTheory_DualEval_evalPt_snd_sum
-- name    : GlobalTheory.DualEval.evalPt_snd_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:32:25.11808+00:00
-- url     : https://prove2.me/theorems/7115cb32-e01b-4941-a59f-aa6080f2ebc5
-- title:
--   Dual Eval: eval Pt snd sum
-- statement:
--   The Dual Eval construction uses the eval Pt snd sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvalRingPointDualNumberSndLinearDerivation.lean#L91-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvalRingPointDualNumberSndLinearDerivation.lean#L91-L128

import Mathlib
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_1e.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalRingPointDualNumberSndLinearDerivation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TangentOrigin
noncomputable section
open GlobalTheory GlobalTheory.DualEval
attribute [local instance] RingHom.ker_isPrime

theorem GlobalTheory.DualEval.evalPt_snd_sum {X : Scheme.{0}} {S K : Type} [CommRing S] [Field K] (G : Sp S ⟶ X)
    (ψ : S →+* K) {ι : Type} [Fintype ι] (θc : ι → (S →+* DualNumber K)) (θ : S →+* DualNumber K)
    (m : ι → K) (h1 : ∀ a s, (θc a s).fst = ψ s) (h2 : ∀ s, (θ s).fst = ψ s)
    (h3 : ∀ s, (θ s).snd = ∑ a, m a * (θc a s).snd) (O : X.Opens) (f : Γ(X, O))
    (h : ⊤ ≤ (spMap θ ≫ G) ⁻¹ᵁ O) (h' : ∀ a, ⊤ ≤ (spMap (θc a) ≫ G) ⁻¹ᵁ O) :
    (evalPt (spMap θ ≫ G) O h f).snd = ∑ a, m a * (evalPt (spMap (θc a) ≫ G) O (h' a) f).snd := by sorry
