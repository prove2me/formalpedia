-- Prove2me | Theorems.hex_c4.hex_1e.Thm_P2M_GlobalTheory_T_isUnit_of_stable_line__a17987136083
-- name    : P2M_GlobalTheory_T_isUnit_of_stable_line__a17987136083
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:40:54.583478+00:00
-- url     : https://prove2.me/theorems/c41e1667-1183-5f28-bd48-b5388752763f
-- title:
--   P2 M Global Theory T is Unit of stable line  a17987136083: P2 M Global Theory T is Unit of stable line  a17987136083
-- statement:
--   The P2 M Global Theory T is Unit of stable line  a17987136083 construction uses the P2 M Global Theory T is Unit of stable line  a17987136083 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsUnitOfStableLineStatement.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsUnitOfStableLineStatement.lean#L8-L11

import Mathlib
import Definitions.hex_bf.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsUnitOfStableLine
import Mathlib
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LMulBeta
import Definitions.hex_04.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsUnitOfStableLineStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial GlobalTheory.Pst GlobalTheory.MemLoc GlobalTheory.Pst.StLat GlobalTheory.Pst.NoLog
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_isUnit_of_stable_line__a17987136083 : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) [IsDomain P.R.B] (K : FinExt l),
  (∀ b : P.R.B, ¬ ∀ g ∈ GK K, P.actQ g b - b = (kummer P g : ℚ_[l]) • P.tB) → GlobalTheory.RegularRing.LineUnit (P.PD K) →
  ∀ b : Bst P, b ≠ 0 → (∀ g : ↥(GK K), ∃ x : ℚ_[l], actSt P (g : GQ l) b = algebraMap ℚ_[l] (Bst P) x * b) → IsUnit b := by sorry

alias «GlobalTheory».«T».«isUnit_of_stable_line'» := P2M_GlobalTheory_T_isUnit_of_stable_line__a17987136083
