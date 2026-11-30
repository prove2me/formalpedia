-- Prove2me | Theorems.hex_b3.hex_f6.Thm_Formalism_HermitianLattices_Ext_L3_A5_sum_dif
-- name    : Formalism.HermitianLattices.Ext.L3.A5.sum_dif
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T06:44:00.666535+00:00
-- url     : https://prove2.me/theorems/b3f639f9-6537-40f0-a28d-6e07e8ad42ba
-- title:
--   A5: sum dif
-- statement:
--   The A5 construction uses the sum dif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GL3MeanSquares/GenusMeanAsymptotics/UnimodularClassRepresentatives/SummableSqGeom.lean#L50-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GL3MeanSquares/GenusMeanAsymptotics/UnimodularClassRepresentatives/SummableSqGeom.lean#L50-L56

import Mathlib
import Definitions.hex_cf.hex_4a.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SummableSqGeom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Finset
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.A5
variable {ι : Type*}

theorem Formalism.HermitianLattices.Ext.L3.A5.sum_dif (R : ι → ℕ → ℝ) (hR : ∀ i, R i 0 = 1) (i : ι) (J : ℕ) :
    ∑ j ∈ range (J + 1), dif R i j = R i J := by sorry
