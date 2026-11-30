-- Prove2me | Theorems.hex_96.hex_f3.Thm_GlobalTheory_Dec_LowFix_wt_single
-- name    : GlobalTheory.Dec.LowFix.wt_single
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:46:29.192331+00:00
-- url     : https://prove2.me/theorems/96f3a416-a19e-526a-a641-80d60aa9955b
-- title:
--   Low Fix: wt single
-- statement:
--   The Low Fix construction uses the wt single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LowestWeightVectorFixedByLowerUnitriangular.lean#L101-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LowestWeightVectorFixedByLowerUnitriangular.lean#L101-L173

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_a5.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowestWeightVectorFixedByLowerUnitriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.LowFix
variable {n : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

theorem GlobalTheory.Dec.LowFix.wt_single {ε : Fin n → Bool} {τ : Matrix (Fin n) (Fin n) ℂ → (W →L[ℂ] W)}
    (hτ : IsCRepOn (KC ε) τ) {D : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] (W →L[ℂ] W)}
    (hD : ∀ N v, HasDerivAt (fun z : ℂ => τ (1 + z • N) v) (D N v) 0)
    {abelian₂ : Fin n → ℝ} {w : W} (hw : IsWtOn (Kset ε) τ (-abelian₂) w)
    {a b : Fin n} (hab : b < a) (he : ε a = ε b) :
    IsWtOn (Kset ε) τ (-(abelian₂ - root a b)) (D (Matrix.single a b 1) w) := by sorry
