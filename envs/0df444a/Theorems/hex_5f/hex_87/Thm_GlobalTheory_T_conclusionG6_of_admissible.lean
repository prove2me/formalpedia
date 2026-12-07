-- Prove2me | Theorems.hex_5f.hex_87.Thm_GlobalTheory_T_conclusionG6_of_admissible
-- name    : GlobalTheory.T.conclusionG6_of_admissible
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:04:50.529378+00:00
-- url     : https://prove2.me/theorems/5f871dc3-7518-5f61-a27a-158f02788607
-- title:
--   T: conclusion G6 of admissible
-- statement:
--   The T construction uses the conclusion G6 of admissible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PrvG6OfAdmissibleStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PrvG6OfAdmissibleStatement.lean#L6-L7

import Mathlib
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConclusionG6OfAdmissible
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_3f.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrvG6OfAdmissibleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.conclusionG6_of_admissible : ∀ D : D7, SumRepresentations.admitted D → RbEx D → SumRepresentations.ConclusionG6 D := by sorry
