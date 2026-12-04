-- Prove2me | Theorems.hex_db.hex_06.Thm_GlobalTheory_TypeSum_domBy_derFam
-- name    : GlobalTheory.TypeSum.domBy_derFam
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:19:42.727609+00:00
-- url     : https://prove2.me/theorems/db066ee6-8726-5b0b-849c-131345e889d8
-- title:
--   Type Sum: dom By der Fam
-- statement:
--   The Type Sum construction uses the dom By der Fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormSubLeOfDerivIcc.lean#L26-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormSubLeOfDerivIcc.lean#L26-L98

import Mathlib
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_7f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSubLeOfDerivIcc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.TypeSum
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.TypeSum.domBy_derFam (n : ℕ) (ε : Fin n → Bool) (Z : Set (Mx n)) (C : ℝ) (N : ℕ) (F Φ : List (Mx n) → Mx n → ℂ)
    (g : Mx n) (hZ : IsCompact Z) (hZU : Z ⊆ UJset ε) (hC : 0 ≤ C) (hg : g ∈ UJset ε) (hF : IsDerFam ε F)
    (hG : FamGrowth ε N F) (hΦ : IsDerFam ε Φ) (h0 : DomBy ε Z C g (F []) (Φ [])) (l : List (Mx n))
    (hl : ∀ Y ∈ l, Y ∈ lieSet ε) : DomBy ε Z C g (F l) (Φ l) := by sorry
