-- Prove2me | Theorems.hex_83.hex_0f.Thm_Formalism_L2_G_EvLe_evValC_le
-- name    : Formalism.L2.G.EvLe.evValC_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:38:19.815607+00:00
-- url     : https://prove2.me/theorems/830f2e39-695b-53a8-962e-aa5b583093e8
-- title:
--   Ev Le: ev Val C le
-- statement:
--   The Ev Le construction uses the ev Val C le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartRank/NuOfAntiEv.lean#L141-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartRank/NuOfAntiEv.lean#L141-L144

import Definitions.hex_8b.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylLatticeDescentHolds
import Definitions.hex_16.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypFormsCl
import Definitions.hex_ed.hex_02.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SwRowGenMonomial
import Definitions.hex_85.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_NuOfAntiEv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.BasicNotions Formalism.L2.Forms
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.EvLe
open Formalism.L2.G.Cmp Formalism.L2.G.RelativeIndexFlags Formalism.L2.G.RelativeIndexFlags.Core
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (P : Places p O Kf) {Tau : Type} [Fintype Tau] {n : ℕ}

theorem Formalism.L2.G.EvLe.evValC_le (h : P.m + 1 = n) (pos : (Σ v : Fin P.nV, Fin (P.n' v)) ≃ Tau) (G : Tau → Matrix (Fin n) (Fin n) ℂ)
    (M : Tau → GL (Fin n) ℂ) (lam : Tau → DomWeight n) (hw : WtTie P h pos lam) :
    (VtupR P ℂ).map (evC P h pos G (fun τ => (M τ : Matrix (Fin n) (Fin n) ℂ))) ≤ ValC G lam := by sorry
