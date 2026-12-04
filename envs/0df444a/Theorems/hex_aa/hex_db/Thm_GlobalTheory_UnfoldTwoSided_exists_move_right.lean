-- Prove2me | Theorems.hex_aa.hex_db.Thm_GlobalTheory_UnfoldTwoSided_exists_move_right
-- name    : GlobalTheory.UnfoldTwoSided.exists_move_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:27:20.255403+00:00
-- url     : https://prove2.me/theorems/aadbb1a5-9592-531c-9217-1e37ea54add9
-- title:
--   Unfold Two Sided: exists move right
-- statement:
--   The Unfold Two Sided construction uses the exists move right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsMoveRight.lean#L32-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsMoveRight.lean#L32-L44

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_62.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRowFrame
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
import Definitions.hex_c6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharacterArgumentFirstParabolicShift
import Definitions.hex_00.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralDivUniformizerOfRedZero
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMoveRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TwU Classical GlobalTheory.QNormal GlobalTheory.UnfoldLaw
noncomputable section
open GlobalTheory GlobalTheory.UnfoldTwoSided
variable {F : Type} [Field F] {n' c' n c : ℕ} {r : (Fin (n' + c') → F) ≃ₗ[F] (Fin (n' + c') → F)} {g : (Fin n' → F) ≃ₗ[F] (Fin n' → F)}

theorem GlobalTheory.UnfoldTwoSided.exists_move_right (hc : 1 ≤ c) (hc' : c' = c + 1) (hr : r ∈ Loc.R1 F n' c')
    (hg : ∀ x, r (Loc.inX F n' c' x) = Loc.inX F n' c' (g x)) (xj : (Fin n' → F) →ₗ[F] (Fin n → F)) :
    ∃ T : (Loc.FC n' c' n c → F) ≃ (Loc.FC n' c' n c → F),
      ∀ t, Loc.xx1 xj t ∘ₗ r.toLinearMap = Loc.xx1 (xj ∘ₗ g.toLinearMap) (T t) := by sorry
