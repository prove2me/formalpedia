-- Prove2me | Theorems.hex_85.hex_3a.Thm_Formalism_MainNotions_DIV_Inh_adj_omE
-- name    : Formalism.MainNotions.DIV.Inh.adj_omE
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:03:21.491625+00:00
-- url     : https://prove2.me/theorems/853aae51-15b6-434d-b4c3-2908030d8102
-- title:
--   Inh: adj om E
-- statement:
--   The Inh construction uses the adj om E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/THProvA.lean#L587-L606
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/THProvA.lean#L587-L606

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
open MvPolynomial
variable {p q r s : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ι : Pol p q r s →ₗ[ℂ] H)
variable {ι}

theorem Formalism.MainNotions.DIV.Inh.adj_omE (hIP : FockIP ι) (l l' : Ln p q r s) :
    IsAdj ι (omE l l') ((eps l * eps l') • omE l' l) := by sorry
