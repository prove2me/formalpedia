-- Prove2me | Theorems.hex_93.hex_c0.Thm_GlobalTheory_SmallThetaModules_nonempty_locP
-- name    : GlobalTheory.SmallThetaModules.nonempty_locP
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T07:49:36.763019+00:00
-- url     : https://prove2.me/theorems/93c02d4d-5304-5497-bb57-3f5d1a5373c7
-- title:
--   Small Theta Modules: nonempty loc P
-- statement:
--   The Small Theta Modules construction uses the nonempty loc P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NotForallNonemptyLocP.lean#L203-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NotForallNonemptyLocP.lean#L203-L207

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_1a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaXNonemptyProvisional
import Definitions.hex_64.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotForallNonemptyLocP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.KudlaSiegelWeil
open GlobalTheory GlobalTheory.SmallThetaModules
variable {D : D7} {X : ThetaX D}

theorem GlobalTheory.SmallThetaModules.nonempty_locP : ∀ (D : D7) (X : ThetaX D) (L : Formalism.MainNotions.KudlaSiegelWeil.LocW D X),
    (∀ (V W : Formalism.MainNotions.KudlaSiegelWeil.HS D) (l : ∀ v, L.SchL V W v →ₗ[ℂ] ℂ), {v | l v (L.vac V W v) ≠ 1}.Finite →
      ∃ Λ : X.Sch V W →ₗ[ℂ] ℂ, ∀ φ, Formalism.MainNotions.KudlaSiegelWeil.Restr (L.vac V W) φ →
        Λ (L.pure V W φ) = ∏ᶠ v, l v (φ v)) → Nonempty (Formalism.MainNotions.KudlaSiegelWeil.LocP L) := by sorry
