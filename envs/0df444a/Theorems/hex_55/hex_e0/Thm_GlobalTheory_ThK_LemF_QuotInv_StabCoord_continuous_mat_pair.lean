-- Prove2me | Theorems.hex_55.hex_e0.Thm_GlobalTheory_ThK_LemF_QuotInv_StabCoord_continuous_mat_pair
-- name    : GlobalTheory.ThK.LemF.QuotInv.StabCoord.continuous_mat_pair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:44:05.559485+00:00
-- url     : https://prove2.me/theorems/55e00d6b-0e27-5048-803e-62570081f727
-- title:
--   Stab Coord: continuous mat pair
-- statement:
--   The Stab Coord construction uses the continuous mat pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousMatPair.lean#L102-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousMatPair.lean#L102-L105

import Mathlib
import Definitions.hex_5e.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabAtPair
import Definitions.hex_fe.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousMatPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF GlobalTheory.ThK.LemF.QuotInv GlobalTheory.ThK.LemF.QuotInv.StabCoord
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF.QuotInv
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E}
variable {R : Type} [Zero R] {ev : AF F → R}

theorem GlobalTheory.ThK.LemF.QuotInv.StabCoord.continuous_mat_pair (X : Spc F E n) (ev : AF F → R) (x y : Fin n → E) :
    Continuous fun l : stabAtPair σ X ev x y => mat l.1.1.1 := by sorry
