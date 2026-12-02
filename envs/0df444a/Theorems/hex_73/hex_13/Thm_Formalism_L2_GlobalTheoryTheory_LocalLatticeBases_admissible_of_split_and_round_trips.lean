-- Prove2me | Theorems.hex_73.hex_13.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_admissible_of_split_and_round_trips
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.admissible_of_split_and_round_trips
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:27:44.045049+00:00
-- url     : https://prove2.me/theorems/731347d4-73ae-5e4f-8eca-593988fed5af
-- title:
--   Local Lattice Bases: admissible of split and round trips
-- statement:
--   The Local Lattice Bases construction uses the admissible of split and round trips property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/AdmissibleOfSplitAndRoundTrips.lean#L199-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/AdmissibleOfSplitAndRoundTrips.lean#L199-L203

import Definitions.hex_95.hex_61.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusNoKernelOfFrobeniusSimilitude
import Definitions.hex_eb.hex_bb.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ComplementSmulLocalExtensionMatrix
import Definitions.hex_ba.hex_87.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_AdmissibleOfSplitAndRoundTrips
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
open NumberField IsDedekindDomain Formalism.UG Classical Matrix Formalism.BasicNotions Formalism.L2.Forms
open scoped TensorProduct
variable {D : D7} {u : D.what₂.Word}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.admissible_of_split_and_round_trips
    (hS : ∀ (D : D7) (u : D.what₂.Word) (Tf : FormsTied D u), ChiFin Tf → SplitAtT Tf.atT)
    (hR : ∀ (D : D7) (u : D.what₂.Word), FormsCompatible D u → Formalism.MainNotions.product_first_zeroth_parts.RoundUp D u ∧ Formalism.MainNotions.product_first_zeroth_parts.RoundDn D u) :
    LinkAdmT := by sorry
