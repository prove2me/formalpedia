-- Prove2me | Theorems.hex_a6.hex_cb.Thm_automorphism_lattice_finite
-- name    : automorphism_lattice_finite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:44:44.722585+00:00
-- url     : https://prove2.me/theorems/a6cbc2c6-72e9-5dbb-a309-b3dc0cb7440e
-- title:
--   automorphism lattice finite: automorphism lattice finite
-- statement:
--   The automorphism lattice finite construction uses the automorphism lattice finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/AutLzFinite.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/AutLzFinite.lean#L7-L8

import Mathlib
import Definitions.hex_46.hex_94.Def_Formalism_PeriodIntegrals_AutLzFinite
import Definitions.hex_30.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeAutomorphismFiniteness_AutLzFinMain
import Definitions.hex_d0.hex_fe.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AutLzFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem automorphism_lattice_finite (D : Formalism.BasicNotions.D7) : PI.AutLzFinite.AutLzFin D := by sorry
