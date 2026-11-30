-- Prove2me | Theorems.hex_56.hex_2d.Thm_Formalism_QuantumDeterminants_N_F
-- name    : Formalism.QuantumDeterminants.N_F
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T05:13:08.459221+00:00
-- url     : https://prove2.me/theorems/562ddce5-65e5-410d-9321-b371d29b582e
-- title:
--   Quantum Determinants: N F
-- statement:
--   The Quantum Determinants construction uses the N F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FormalDegreeBessel/FormalDegreeRatio/GroupFactorizationHolds.lean#L114-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FormalDegreeBessel/FormalDegreeRatio/GroupFactorizationHolds.lean#L114-L164

import Mathlib
import Definitions.hex_46.hex_e5.Def_Formalism_FormalDegreeBessel_StatementG
import Definitions.hex_48.hex_ef.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GroupFactorizationHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.QuantumDeterminants

theorem Formalism.QuantumDeterminants.N_F {k r : ℕ} {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z)
    {m : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hm : m ∈ Nset k r) :
    m * Fm k r z = Fm k r z * Uof k r z m := by sorry
