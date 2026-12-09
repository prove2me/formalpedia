-- Prove2me | Theorems.hex_a9.hex_ac.Thm_GlobalTheory_RankHostFacts_two_le_r_and_fdeg
-- name    : GlobalTheory.RankHostFacts.two_le_r_and_fdeg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T19:32:14.350883+00:00
-- url     : https://prove2.me/theorems/a9ac3c8d-a330-58f4-8130-d06dba17700b
-- title:
--   Rank Host Facts: two le r and fdeg
-- statement:
--   The Rank Host Facts construction uses the two le r and fdeg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoLeHermitianRankAndHostDegreeEq.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoLeHermitianRankAndHostDegreeEq.lean#L10-L14

import Mathlib
import Definitions.hex_8a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsRestFurther
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_8f.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostSize
import Definitions.hex_69.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLeHermitianRankAndHostDegreeEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.FWT GlobalTheory.CovTop
open scoped TensorProduct
open GlobalTheory GlobalTheory.RankHostFacts

theorem GlobalTheory.RankHostFacts.two_le_r_and_fdeg (D : D7) : 2 ≤ D.R.r ∧ ReciprocityTheory.ChartRestriction.G.FD.fdeg D.host.E = D.R.f := by sorry
