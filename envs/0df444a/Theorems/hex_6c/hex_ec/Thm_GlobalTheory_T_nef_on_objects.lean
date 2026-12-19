-- Prove2me | Theorems.hex_6c.hex_ec.Thm_GlobalTheory_T_nef_on_objects
-- name    : GlobalTheory.T.nef_on_objects
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T07:36:13.250646+00:00
-- url     : https://prove2.me/theorems/6cec3e7d-cdbe-5878-b1ea-f51b86930181
-- title:
--   T: nef on objects
-- statement:
--   The T construction uses the nef on objects property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NefOnObjectsStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NefOnObjectsStatement.lean#L9-L10

import Mathlib
import Definitions.hex_e3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefOnObjects
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_b7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefOnObjectsStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.nef_on_objects : GlobalTheory.CovTop.HypothesesXH → Hypotheses2 → HypothesesH → OnObj fun _ _ A _ _ _ => NefAt A := by sorry
