-- Prove2me | Theorems.hex_8d.hex_fa.Thm_Formalism_L2_SG_Pf_re_hermitian_combination_nonpos
-- name    : Formalism.L2.SG.Pf.re_hermitian_combination_nonpos
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:16:01.51929+00:00
-- url     : https://prove2.me/theorems/8dfa4cf6-936f-5d33-916e-dedcdd15a21d
-- title:
--   Pf: re hermitian combination nonpos
-- statement:
--   The Pf construction uses the re hermitian combination nonpos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ReHermitianCombinationNonpos.lean#L655-L660
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ReHermitianCombinationNonpos.lean#L655-L660

import Definitions.hex_69.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Corank
import Definitions.hex_6f.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_FlagVectorMemLocalization
import Definitions.hex_19.hex_23.Def_Lemmata_GeneralBFactThirdForm_Imports
import Definitions.hex_ee.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ReHermitianCombinationNonpos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat

theorem Formalism.L2.SG.Pf.re_hermitian_combination_nonpos (a b z : ℂ) (T : ℝ) (hz : z.re ≤ 0) (hT : 0 ≤ T) :
    (starRingEnd ℂ a * a * z + starRingEnd ℂ b * b * (-(T : ℂ))).re ≤ 0 := by sorry
