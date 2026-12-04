-- Prove2me | Theorems.hex_80.hex_af.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rank_zero_le_admissible_bound
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rank_zero_le_admissible_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:21:03.428811+00:00
-- url     : https://prove2.me/theorems/80afcdc3-c860-5c74-8eaf-1c70e03a992a
-- title:
--   Local Lattice Bases: rank zero le admissible bound
-- statement:
--   The Local Lattice Bases construction uses the rank zero le admissible bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/AdmissibleStabilisersOfCompatibleForms.lean#L134-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/AdmissibleStabilisersOfCompatibleForms.lean#L134-L138

import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_6e.hex_e9.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GramTotallyDefinite
import Definitions.hex_85.hex_32.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_AdmissibleStabilisersOfCompatibleForms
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
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {D : D7} {u : D.what₂.Word}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rank_zero_le_admissible_bound : D.R.N 0 ≤ aOf D.R 0 := by sorry
