-- Prove2me | Theorems.hex_78.hex_a2.Thm_Formalism_L2_Pj_Crude_crDiagExp_off
-- name    : Formalism.L2.Pj.Crude.crDiagExp_off
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T08:36:06.422497+00:00
-- url     : https://prove2.me/theorems/78a2b611-68e0-451d-a22d-6acd969d3c50
-- title:
--   Crude: cr Diag Exp off
-- statement:
--   The Crude construction uses the cr Diag Exp off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/CrudeMin.lean#L382-L385
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/CrudeMin.lean#L382-L385

import Definitions.hex_e6.hex_fd.Def_Formalism_LocalToGlobal_ProjectiveLattices_RowDeg
import Definitions.hex_cf.hex_c1.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeMin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.Crude
open MvPolynomial Formalism.L2.Pj
variable {T : Type} [Fintype T] [DecidableEq T] (r : T → ℕ) (n : ℕ)
variable {r n}

theorem Formalism.L2.Pj.Crude.crDiagExp_off (β : (Σ σ : T, Fin (r σ)) → Fin n) (a : T → ℕ → ℕ) (ℓ : Letter T r n)
    (h : ∀ p, crDl β p ≠ ℓ) : diagExp r n β a ℓ = 0 := by sorry
