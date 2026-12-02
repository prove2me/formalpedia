-- Prove2me | Theorems.hex_61.hex_83.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwE_loc_Ow
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwE_loc_Ow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T09:45:04.872646+00:00
-- url     : https://prove2.me/theorems/6183a5c7-d727-5e8e-8fd3-3f3c835d5ab9
-- title:
--   Local Lattice Bases: bw E loc Ow
-- statement:
--   The Local Lattice Bases construction uses the bw E loc Ow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLocElim.lean#L204-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLocElim.lean#L204-L230

import Definitions.hex_71.hex_bd.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfDecompGlob
import Definitions.hex_34.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocElim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions NumberField
open Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms
open scoped Matrix
variable (D : D7) (u : D.what₂.Word)

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwE_loc_Ow (w : D.what₂.places.Pl) : bwE_Loc (bwA_Ow D w) := by sorry
