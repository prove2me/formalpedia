-- Prove2me | Theorems.hex_99.hex_d0.Thm_Formalism_L2_GlobalTheoryTheory_LemB_G0_local_global_lattice_level_zero
-- name    : Formalism.L2.GlobalTheoryTheory.LemB.G0.local_global_lattice_level_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:14:58.372839+00:00
-- url     : https://prove2.me/theorems/99d04fce-1fd6-51fe-a887-510a32186d5e
-- title:
--   G0: local global lattice level zero
-- statement:
--   The G0 construction uses the local global lattice level zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/CoordinateLengths/LocalGlobalOfBasisIndependence.lean#L93-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/CoordinateLengths/LocalGlobalOfBasisIndependence.lean#L93-L94

import Definitions.hex_63.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocInd
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_68.hex_7b.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_LocalGlobalOfBasisIndependence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LemB Formalism.L2.GlobalTheoryTheory.LemB.G0
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField Classical Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open scoped Matrix
variable (D : D7) (u : D.what₂.Word)

theorem Formalism.L2.GlobalTheoryTheory.LemB.G0.local_global_lattice_level_zero (Tt : Forms0 D u) : BwLocGlob0 D u Tt := by sorry
