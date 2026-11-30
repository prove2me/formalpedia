-- Prove2me | Theorems.hex_52.hex_ae.Thm_GlobalTheory_T_tensorial_form_pullback_split
-- name    : GlobalTheory.T.tensorial_form_pullback_split
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:36:45.443443+00:00
-- url     : https://prove2.me/theorems/52ae8aea-ab4b-4e55-aec0-113bb7ee7f31
-- title:
--   T: tensorial form pullback split
-- statement:
--   The T construction uses the tensorial form pullback split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorialFormPullbackSplitStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorialFormPullbackSplitStatement.lean#L9-L10

import Mathlib
import Definitions.hex_db.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorialFormPullbackSplit
import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_0b.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorialFormPullbackSplitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tensorial_form_pullback_split : ∀ {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E'] {g n : ℕ} (τ' : E' → Matrix (Fin g) (Fin g) ℂ) (h' : Pt E' g → ℝ) (β : Fin n → E') (u : ℝ) (R : Pt E' g → Ext (n + n + g)) (P : Pt E' g) (A Ab : E → Ext (n + n + g)) (ψ : Fin n → E' →L[ℂ] E), (∀ v w, A (v + w) = A v + A w) → (∀ v, A (Complex.I • v) = Complex.I • A v) → (∀ v w, Ab (v + w) = Ab v + Ab w) → (∀ v, Ab (Complex.I • v) = -Complex.I • Ab v) → (∀ i k, ψ i (β k) = ψ k (β i)) → R P = 0 → (∀ w : Pt E' g, fderiv ℝ R P w = ∑ i, (wedge (dt g i) (A (ψ i w.1)) + wedge (dtb g i) (Ab (ψ i w.1)))) → superconn τ' h' β u R P = 0 := by sorry
