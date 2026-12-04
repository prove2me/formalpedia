-- Prove2me | Theorems.hex_c6.hex_1c.Thm_P2M_Formalism_L2_SG_Pf_SlabNDensePf_JBf__graded_075695cb8d7f
-- name    : P2M_Formalism_L2_SG_Pf_SlabNDensePf_JBf__graded_075695cb8d7f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T14:14:52.136689+00:00
-- url     : https://prove2.me/theorems/c61c5db2-2145-574d-ab21-e33b6c46ef7d
-- title:
--   P2 M Formalism L2 SG Pf Slab NDense Pf JBf  graded 075695cb8d7f: P2 M Formalism L2 SG Pf Slab NDense Pf JBf  graded 075695cb8d7f
-- statement:
--   The P2 M Formalism L2 SG Pf Slab NDense Pf JBf  graded 075695cb8d7f construction uses the P2 M Formalism L2 SG Pf Slab NDense Pf JBf  graded 075695cb8d7f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SlabNDenseFin.lean#L173-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SlabNDenseFin.lean#L173-L174

import Mathlib
import Definitions.hex_ba.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDenseSteps
import Definitions.hex_be.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDenseRat
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_61.hex_ff.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictLat
import Definitions.hex_64.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDenseFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SlabNDensePf
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip Formalism.L2.SG.Pf.UnipB PIW.AdelClassFin
variable {D : D7} (X : HidaSetting D)
attribute [local instance] starRA

theorem P2M_Formalism_L2_SG_Pf_SlabNDensePf_JBf__graded_075695cb8d7f : Graded (lvk X) (2 * D.R.rS + 2) (JBf' X) := by sorry

alias «Formalism».«L2».«SG».«Pf».«SlabNDensePf».«JBf'_graded» := P2M_Formalism_L2_SG_Pf_SlabNDensePf_JBf__graded_075695cb8d7f
