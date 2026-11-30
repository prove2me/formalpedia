-- Prove2me | Theorems.hex_9b.hex_37.Thm_PositivityTheory_ThKR_Sieg_char_conj
-- name    : PositivityTheory.ThKR.Sieg.char_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:38:05.800471+00:00
-- url     : https://prove2.me/theorems/9b3768fe-9f98-54f2-aee5-a6e1624ab456
-- title:
--   Sieg: char conj
-- statement:
--   The Sieg construction uses the char conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/SiegelMod.lean#L364-L481
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/SiegelMod.lean#L364-L481

import Definitions.hex_60.hex_18.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelHaar
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_3a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddEquivAddHaarCharEqOfIsOpenEmbeddingRestrictStatement
import Definitions.hex_32.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddEquivAddHaarCharProdCongrStatement
import Definitions.hex_4b.hex_37.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory MeasureTheory.Measure Topology Set Matrix
open Formalism.UG (cT cT_mul cT_one)
open scoped NNReal ENNReal Pointwise
open PositivityTheory PositivityTheory.ThKR PositivityTheory.ThKR.Sieg
variable {R : Type} [CommRing R] {s : R →+* R} {n k : ℕ} {J : Matrix (Fin n) (Fin n) R} {X Y : Matrix (Fin n) (Fin k) R}
variable [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [LocallyCompactSpace R] [SecondCountableTopology R]
attribute [local instance] msMat
attribute [local instance] PositivityTheory.ThKR.Sieg._p2m_local_instance_60f0ac3fd5_285

theorem PositivityTheory.ThKR.Sieg.char_conj [Invertible (2 : R)] (h : Fr s J X Y) (hs : Continuous s) (ω : Rˣ) (hω : s ω = -ω) {u : Rˣ} (hu : s u = u)
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [SecondCountableTopology H] [T2Space H] [MeasurableSpace H] [BorelSpace H] (j : H →* GL (Fin n) R)
    (hj : IsEmbedding j) (hU : ∀ p, cT s (j p).1 * J * (j p).1 = J) (hP : ∀ p, ∃ B : Matrix (Fin k) (Fin k) R, (j p).1 * X = X * B)
    (hN : ∀ x, ∃ p, (j p).1 = h.nMat x) (b : H) (bX : (j b).1 * X = u.1 • X) (bY : (j b).1 * Y = u⁻¹.1 • Y)
    (bZ : ∀ (m : ℕ) (Z : Matrix (Fin n) (Fin m) R), cT s X * J * Z = 0 → cT s Y * J * Z = 0 → (j b).1 * Z = Z)
    (φ : H ≃ₜ* H) (hφ : ∀ p, φ p = b * p * b⁻¹) :
    mulEquivHaarChar φ * addEquivAddHaarChar (scalM k k u) = addEquivAddHaarChar (scalM n k u) := by sorry
