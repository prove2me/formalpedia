-- Prove2me | Theorems.hex_83.hex_dc.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_local_diamonds_of_split
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.local_diamonds_of_split
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:49:44.394234+00:00
-- url     : https://prove2.me/theorems/83dc7b2f-7e59-52c8-8f65-99e47e0da426
-- title:
--   Local Lattice Bases: local diamonds of split
-- statement:
--   The Local Lattice Bases construction uses the local diamonds of split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/AdmissibleOfSplitAndRoundTrips.lean#L190-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/AdmissibleOfSplitAndRoundTrips.lean#L190-L194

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.local_diamonds_of_split (Tf : FormsTied D u) (hs : SplitAtT Tf.atT) : LocalDiamondElementsExist Tf := by sorry
