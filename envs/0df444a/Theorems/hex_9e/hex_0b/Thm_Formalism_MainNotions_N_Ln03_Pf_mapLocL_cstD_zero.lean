-- Prove2me | Theorems.hex_9e.hex_0b.Thm_Formalism_MainNotions_N_Ln03_Pf_mapLocL_cstD_zero
-- name    : Formalism.MainNotions.N.Ln03.Pf.mapLocL_cstD_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:40:03.67973+00:00
-- url     : https://prove2.me/theorems/9e0bf1c7-2ce4-5a17-b62b-1af7d74066f5
-- title:
--   Pf: map Loc L cst D zero
-- statement:
--   The Pf construction uses the map Loc L cst D zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfMapLocL.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfMapLocL.lean#L19-L20

import Definitions.hex_a6.hex_50.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinalLevelsOf
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_ba.hex_44.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfMapLocL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G TensorProduct
variable {LL Ks D D₂ : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
  [AddCommGroup D₂] [Module LL D₂]

theorem Formalism.MainNotions.N.Ln03.Pf.mapLocL_cstD_zero : cstD (LL := LL) (D := D) Ks 0 = 0 := by sorry
