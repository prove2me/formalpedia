-- Prove2me | Theorems.hex_a9.hex_1e.Thm_GlobalTheory_FormsDescent_repr_mem_of_isRat
-- name    : GlobalTheory.FormsDescent.repr_mem_of_isRat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:56:01.101486+00:00
-- url     : https://prove2.me/theorems/a91e4db9-3097-53c6-a881-716e6c1313ad
-- title:
--   Forms Descent: repr mem of is Rat
-- statement:
--   The Forms Descent construction uses the repr mem of is Rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HasRatBasisOfAct.lean#L93-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HasRatBasisOfAct.lean#L93-L118

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_8d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HasRatBasisOfAct
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IndefR.Bridge Formalism.L2.DIV Formalism.DivisionValues Formalism.L2.Col NumberField MeasureTheory Polynomial
noncomputable section
open GlobalTheory GlobalTheory.FormsDescent
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : CSD K)

theorem GlobalTheory.FormsDescent.repr_mem_of_isRat (h : S.HasRatBasis) (f : S.Forms) (hf : S.IsRat (f : S.Cl → S.V)) (a : Fin S.dim) :
    S.basis.repr f a ∈ cmMax K := by sorry
