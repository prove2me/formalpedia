-- Prove2me | Theorems.hex_68.hex_5c.Thm_Formalism_MainNotions_DIV_Inh_IsAdj_smul
-- name    : Formalism.MainNotions.DIV.Inh.IsAdj.smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:03:44.625059+00:00
-- url     : https://prove2.me/theorems/685c4937-5eaf-4ac9-90a2-b74ee6709796
-- title:
--   Is Adj: smul
-- statement:
--   The Is Adj construction uses the smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/THProvA.lean#L513-L516
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/THProvA.lean#L513-L516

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

theorem Formalism.MainNotions.DIV.Inh.IsAdj.smul {T T' : Module.End ℂ (Pol p q r s)} (c : ℂ) (h : IsAdj ι T T') :
    IsAdj ι (c • T) (star c • T') := by sorry
