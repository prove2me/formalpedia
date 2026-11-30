-- Prove2me | Theorems.hex_bf.hex_4c.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwL_lcInt
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwL_lcInt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:25:49.718367+00:00
-- url     : https://prove2.me/theorems/bf4c60ad-35b4-523d-8701-0bf555cc77de
-- title:
--   Local Lattice Bases: bw L lc Int
-- statement:
--   The Local Lattice Bases construction uses the bw L lc Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLcInt.lean#L47-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PBwLcInt.lean#L47-L63

import Definitions.hex_44.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwDecomp
import Definitions.hex_2a.hex_8b.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_ExistsDenOfIsCompact
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms
variable (D : D7) (u : D.what₂.Word)
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwL_lcInt (Tt : FormsTied D u) : BwLcInt D u := by sorry
