-- Prove2me | Theorems.hex_78.hex_66.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rank_zero_le_type_level
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rank_zero_le_type_level
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T12:43:36.645857+00:00
-- url     : https://prove2.me/theorems/786610b5-62ef-5188-998f-376a495ace7f
-- title:
--   Local Lattice Bases: rank zero le type level
-- statement:
--   The Local Lattice Bases construction uses the rank zero le type level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/EqOneOfCoprimeTorsionTwoPrimes.lean#L562-L565
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/EqOneOfCoprimeTorsionTwoPrimes.lean#L562-L565

import Definitions.hex_d2.hex_21.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_Statement
import Definitions.hex_64.hex_6c.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_OneAddPowOfSq
import Definitions.hex_dd.hex_c5.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_EqOneOfCoprimeTorsionTwoPrimes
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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rank_zero_le_type_level : D.R.N 0 ≤ aOf D.R 0 := by sorry
