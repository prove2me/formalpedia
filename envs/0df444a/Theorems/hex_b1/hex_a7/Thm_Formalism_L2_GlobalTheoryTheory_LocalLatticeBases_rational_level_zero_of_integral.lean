-- Prove2me | Theorems.hex_b1.hex_a7.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rational_level_zero_of_integral
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rational_level_zero_of_integral
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:49:30.41476+00:00
-- url     : https://prove2.me/theorems/b1a7c5f1-2a78-50fa-9987-46de76ff940b
-- title:
--   Local Lattice Bases: rational level zero of integral
-- statement:
--   The Local Lattice Bases construction uses the rational level zero of integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/CongruenceNoKernelOfHeckeRamified.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/CongruenceNoKernelOfHeckeRamified.lean#L39-L42

import Definitions.hex_d2.hex_21.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_Statement
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_03.hex_e2.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_CongruenceNoKernelOfHeckeRamified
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
variable {D u}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rational_level_zero_of_integral (w : D.what₂.places.Pl) (hw : OverT D u w) (hs : (D.fm u).seenP w = true) (h4 : HeckeIntegralLevelZero D u) :
    Rat0 D u := by sorry
