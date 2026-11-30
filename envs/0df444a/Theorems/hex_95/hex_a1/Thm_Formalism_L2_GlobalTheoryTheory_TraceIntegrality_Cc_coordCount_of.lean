-- Prove2me | Theorems.hex_95.hex_a1.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Cc_coordCount_of
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc.coordCount_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:18:10.355877+00:00
-- url     : https://prove2.me/theorems/95a159bf-da9b-52e3-a316-1381b4e34bce
-- title:
--   Cc: coord Count of
-- statement:
--   The Cc construction uses the coord Count of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PCoordH.lean#L176-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PCoordH.lean#L176-L227

import Definitions.hex_7a.hex_a1.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoordQ
import Definitions.hex_c1.hex_36.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoordH
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open scoped ComplexOrder
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc
variable {E : Type} [Field E] [NumberField E] [StarRing E]
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc.coordCount_of (S : HSpace E) (q : ℕ) (ρ B2 : ℝ) (hρ : 0 ≤ ρ) (hF : GramFac S)
    (hB : ρ ^ (Module.finrank ℚ E * S.rank * S.rank) ≤ Real.exp B2) : CoordCount S q ρ B2 := by sorry
