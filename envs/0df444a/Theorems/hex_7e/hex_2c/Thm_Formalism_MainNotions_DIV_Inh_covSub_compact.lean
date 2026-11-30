-- Prove2me | Theorems.hex_7e.hex_2c.Thm_Formalism_MainNotions_DIV_Inh_covSub_compact
-- name    : Formalism.MainNotions.DIV.Inh.covSub_compact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:03:00.379906+00:00
-- url     : https://prove2.me/theorems/7e2c6bb7-c9c6-4c8d-981c-74e48b0c2872
-- title:
--   Inh: cov Sub compact
-- statement:
--   The Inh construction uses the cov Sub compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/THProvA.lean#L697-L711
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/THProvA.lean#L697-L711

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_06.hex_af.Def_Lemmata_ProductIdentities_ProdInvZpowMulOfProdZpowEqOne
import Definitions.hex_e7.hex_75.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_THProvA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.BasicNotions.TH
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
variable (p q : ℕ)
variable {p q}
variable (p q)
variable {p q : ℕ}

theorem Formalism.MainNotions.DIV.Inh.covSub_compact (h : p = 0 ∨ q = 0) : CompactSpace (covSub p q) := by sorry
