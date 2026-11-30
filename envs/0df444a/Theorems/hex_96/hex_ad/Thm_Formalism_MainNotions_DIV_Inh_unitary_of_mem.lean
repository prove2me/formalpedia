-- Prove2me | Theorems.hex_96.hex_ad.Thm_Formalism_MainNotions_DIV_Inh_unitary_of_mem
-- name    : Formalism.MainNotions.DIV.Inh.unitary_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:16:30.973539+00:00
-- url     : https://prove2.me/theorems/96ad6953-5cfb-4ce0-8b65-e4b1fad1fbec
-- title:
--   Inh: unitary of mem
-- statement:
--   The Inh construction uses the unitary of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/THProvA.lean#L669-L676
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/THProvA.lean#L669-L676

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

theorem Formalism.MainNotions.DIV.Inh.unitary_of_mem (h : p = 0 ∨ q = 0) {g : GL (Ix p q) ℂ} (hg : g ∈ Formalism.UG.Upq p q) :
    (g : Mat p q) ∈ Matrix.unitaryGroup (Ix p q) ℂ := by sorry
