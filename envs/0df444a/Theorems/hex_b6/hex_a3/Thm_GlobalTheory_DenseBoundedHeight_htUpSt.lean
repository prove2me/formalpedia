-- Prove2me | Theorems.hex_b6.hex_a3.Thm_GlobalTheory_DenseBoundedHeight_htUpSt
-- name    : GlobalTheory.DenseBoundedHeight.htUpSt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:23:46.927693+00:00
-- url     : https://prove2.me/theorems/b6a3fe61-3a16-5f7c-ba09-5d1a690b3beb
-- title:
--   Dense Bounded Height: ht Up St
-- statement:
--   The Dense Bounded Height construction uses the ht Up St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AmpleBounded.lean#L28-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AmpleBounded.lean#L28-L76

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_2b.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedOfIsAlgPt
import Definitions.hex_56.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianHeightBoundedBelowStatement
import Definitions.hex_70.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseClosedPointsBoundedHeightStatement
import Definitions.hex_d0.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootHeightLeAbelianHeightStatement
import Definitions.hex_8a.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.DenseBoundedHeight

theorem GlobalTheory.DenseBoundedHeight.htUpSt : Hypotheses2 → HypothesesH → HtUpSt := by sorry
