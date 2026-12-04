-- Prove2me | Theorems.hex_d7.hex_b9.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_local_GL_stabilises_lattice
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.local_GL_stabilises_lattice
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T12:48:36.529499+00:00
-- url     : https://prove2.me/theorems/d7b9a581-0981-5e5a-8e93-9311a36d704a
-- title:
--   Local Lattice Bases: local GL stabilises lattice
-- statement:
--   The Local Lattice Bases construction uses the local GL stabilises lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLocInd.lean#L83-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLocInd.lean#L83-L106

import Definitions.hex_19.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGlob
import Definitions.hex_34.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocElim
import Definitions.hex_63.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocInd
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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField Classical
open scoped Matrix
variable (D : D7)

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.local_GL_stabilises_lattice (w : D.what₂.places.Pl) : BwGLStab D w := by sorry
