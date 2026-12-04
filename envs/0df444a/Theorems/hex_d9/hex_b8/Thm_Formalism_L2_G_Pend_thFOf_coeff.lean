-- Prove2me | Theorems.hex_d9.hex_b8.Thm_Formalism_L2_G_Pend_thFOf_coeff
-- name    : Formalism.L2.G.Pend.thFOf_coeff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:03:46.56095+00:00
-- url     : https://prove2.me/theorems/d9b89874-5f96-5ece-801f-a002528bebe6
-- title:
--   Pend: th FOf coeff
-- statement:
--   The Pend construction uses the th FOf coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/ConditionIffAdditiveMaps.lean#L45-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/ConditionIffAdditiveMaps.lean#L45-L51

import Definitions.hex_e1.hex_6e.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionAlgebraCp
import Definitions.hex_4c.hex_00.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ConditionIffAdditiveMaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
variable {p : ℕ} [Fact p.Prime]
variable (X : Sys p) {T : Type} (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ T)

theorem Formalism.L2.G.Pend.thFOf_coeff
    (F : ∀ j, X.Lt j → X.Lt (j + 1) → MvPowerSeries (T × Fin ((X.Pj (j + 1)).m + 1) × Fin ((X.Pj j).m + 1)) ℂ_[p])
    (j : ℕ) (La : X.Lt j) (La' : X.Lt (j + 1)) (n : X.ZA j →₀ ℕ) :
    (RingHom.id ℂ_[p]) (MvPowerSeries.coeff n (thFOf X pos F j La La')) =
      MvPowerSeries.coeff (n.mapDomain fun z : X.ZA j =>
        (pos ⟨z.1, z.2.1⟩, Fin.cast (rank_eq X (j + 1)).symm z.2.2.2, Fin.cast (rank_eq X j).symm z.2.2.1))
        (F j La La') := by sorry
