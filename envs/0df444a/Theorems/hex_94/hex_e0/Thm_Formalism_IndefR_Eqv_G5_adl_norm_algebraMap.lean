-- Prove2me | Theorems.hex_94.hex_e0.Thm_Formalism_IndefR_Eqv_G5_adl_norm_algebraMap
-- name    : Formalism.IndefR.Eqv.G5.adl_norm_algebraMap
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T07:11:05.089413+00:00
-- url     : https://prove2.me/theorems/94e0dd8b-5a53-4b18-bf15-4646b6efb650
-- title:
--   G5: adl norm algebra Map
-- statement:
--   The G5 construction uses the adl norm algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/AdlEqZeroOfMemNbhd.lean#L69-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/AdlEqZeroOfMemNbhd.lean#L69-L72

import Mathlib
import Definitions.hex_84.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_ExistsDenOfIsCompactAdele
import Definitions.hex_17.hex_ac.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_IntAdCpctOpen
import Definitions.hex_f0.hex_70.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AdlEqZeroOfMemNbhd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.G5
variable {F : Type} [Field F] [NumberField F]
open scoped AdeleRing

theorem Formalism.IndefR.Eqv.G5.adl_norm_algebraMap (x : F) (w : InfinitePlace F) :
    ‖(algebraMap F (InfiniteAdeleRing F) x) w‖ = w x := by sorry
