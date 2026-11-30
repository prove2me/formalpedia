-- Prove2me | Theorems.hex_d5.hex_af.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_lattice_inclusion_iff
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.lattice_inclusion_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:27:51.107778+00:00
-- url     : https://prove2.me/theorems/d5afae61-c121-508c-a42a-ba473f4e4b85
-- title:
--   Local Lattice Bases: lattice inclusion iff
-- statement:
--   The Local Lattice Bases construction uses the lattice inclusion iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/LatticeInclusionFamilyOf.lean#L23-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/LatticeInclusionFamilyOf.lean#L23-L34

import Definitions.hex_d2.hex_21.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_Statement
import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_b2.hex_48.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionFamilyOf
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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts
variable (D : D7) (u : D.what₂.Word)

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.lattice_inclusion_iff : WeightLatticeInclusion D u ↔ BwIncl D u := by sorry
