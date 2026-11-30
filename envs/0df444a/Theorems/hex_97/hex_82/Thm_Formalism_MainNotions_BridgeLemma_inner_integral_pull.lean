-- Prove2me | Theorems.hex_97.hex_82.Thm_Formalism_MainNotions_BridgeLemma_inner_integral_pull
-- name    : Formalism.MainNotions.BridgeLemma.inner_integral_pull
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:57:50.402645+00:00
-- url     : https://prove2.me/theorems/9782966d-edd7-5d63-bfc3-96bd141bd527
-- title:
--   Bridge Lemma: inner integral pull
-- statement:
--   The Bridge Lemma construction uses the inner integral pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/TraceConjMulEqHilbertSchmidt.lean#L306-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/TraceConjMulEqHilbertSchmidt.lean#L306-L317

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_af.hex_b2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_TraceConjMulEqHilbertSchmidt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexOrder
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem Formalism.MainNotions.BridgeLemma.inner_integral_pull (ε : Fin n → Bool) (lam : Fin n → ℝ) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (w : H)
    (X : Matrix (Fin n) (Fin n) ℂ) (hint : Integrable (d30f ε lam σ w X) (Formalism.REAL.muK ε)) (x y : H) :
    ⟪x, (∫ kk, d30f ε lam σ w X kk ∂(Formalism.REAL.muK ε)) y⟫_ℂ =
      ∫ kk, ((wtF lam X (Formalism.REAL.toMK kk) : ℝ) : ℂ) *
        (⟪x, σ (Formalism.REAL.toMK kk) w⟫_ℂ * ⟪σ (Formalism.REAL.toMK kk) w, y⟫_ℂ) ∂(Formalism.REAL.muK ε) := by sorry
