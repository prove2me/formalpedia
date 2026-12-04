-- Prove2me | Theorems.hex_9a.hex_3a.Thm_Formalism_L2_G_Cmp_evC_prod
-- name    : Formalism.L2.G.Cmp.evC_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:47:43.132155+00:00
-- url     : https://prove2.me/theorems/9a3a7b9f-5e0f-5cf0-a1cb-926db696e513
-- title:
--   Cmp: ev C prod
-- statement:
--   The Cmp construction uses the ev C prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/EvenBlockRowActionEval.lean#L72-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/EvenBlockRowActionEval.lean#L72-L82

import Definitions.hex_b7.hex_74.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CmpCMemMIff
import Definitions.hex_b3.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ProdMemSpan
import Definitions.hex_d1.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_EvenBlockRowActionEval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Formalism.GradedWeylDivisibility Formalism.MainNotions.G
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (P : Places p O Kf) {Tau : Type} [Fintype Tau] {n : ℕ}

theorem Formalism.L2.G.Cmp.evC_prod (h : P.m + 1 = n) (pos : (Σ v : Fin P.nV, Fin (P.n' v)) ≃ Tau) (G : Tau → Matrix (Fin n) (Fin n) ℂ)
    (M : Tau → Matrix (Fin n) (Fin n) ℂ) (F : ∀ v, Fin (P.n' v) → MvPolynomial (Fin (P.m + 1) × Fin (P.m + 1)) ℂ)
    (y : Formalism.L2.Forms.Frames G) :
    evC P h pos G M (∏ v, rename (fun x => (⟨v, x⟩ : Var P)) (∏ s, blockEmb ℂ s (F v s))) y =
      ∏ v, ∏ s : Fin (P.n' v), ((zAt P h pos M y.1 v s).det ^ (eAt P v s) *
        eval (fun x => zAt P h pos M y.1 v s x.1 x.2) (F v s)) := by sorry
