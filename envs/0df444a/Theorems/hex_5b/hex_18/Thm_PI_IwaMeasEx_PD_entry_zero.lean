-- Prove2me | Theorems.hex_5b.hex_18.Thm_PI_IwaMeasEx_PD_entry_zero
-- name    : PI.IwaMeasEx.PD.entry_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:44:16.660313+00:00
-- url     : https://prove2.me/theorems/5b18491d-7ec6-51e9-90d7-e145179467a5
-- title:
--   PD: entry zero
-- statement:
--   The PD construction uses the entry zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/MemLeviGLOf.lean#L34-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/MemLeviGLOf.lean#L34-L42

import Definitions.hex_2e.hex_37.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_ParabolicFundamentalDomain
import Definitions.hex_ea.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_MemLeviGLOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.PD
open Matrix Formalism.L2.S.S7.WittLeviSubgroups
variable {R : Type} [CommRing R] {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin n)
variable {e}

theorem PI.IwaMeasEx.PD.entry_zero {Fm Fi : Matrix (Fin n) (Fin n) R} (hF : Fi * Fm = 1) (S : Set ι) {g : GL (Fin n) R}
    (hg : g ∈ Formalism.UG.stabGL (Submodule.span R (cols e Fm '' S))) (s r : ι) (hr : r ∈ S) (hs : s ∉ S) :
    (Fi * (g : Matrix (Fin n) (Fin n) R) * Fm) (e s) (e r) = 0 := by sorry
