-- Prove2me | Theorems.hex_bd.hex_b7.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_ramified_rational_ne_bot
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.ramified_rational_ne_bot
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T12:43:37.582345+00:00
-- url     : https://prove2.me/theorems/bdb75f94-9f98-54bf-b1c8-95006d42a93c
-- title:
--   Local Lattice Bases: ramified rational ne bot
-- statement:
--   The Local Lattice Bases construction uses the ramified rational ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/ExistsIntegerSmulMemOfSpanTop.lean#L36-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/ExistsIntegerSmulMemOfSpanTop.lean#L36-L112

import Definitions.hex_17.hex_91.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedRankEqFinrank
import Definitions.hex_34.hex_32.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedMaxSlopeLe
import Definitions.hex_34.hex_41.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ClearDenominatorsLattice
import Definitions.hex_76.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ExistsIntegerSmulMemOfSpanTop
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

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
open Formalism.BasicNotions NumberField Matrix
variable (D : D7) (u : D.what₂.Word)

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.ramified_rational_ne_bot (h : (D.mem u).A.Mram ≠ ⊥) : (D.fm u).ramSub ≠ ⊥ := by sorry
