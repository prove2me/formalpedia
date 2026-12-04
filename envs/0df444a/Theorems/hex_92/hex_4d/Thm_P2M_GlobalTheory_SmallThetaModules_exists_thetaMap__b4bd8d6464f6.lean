-- Prove2me | Theorems.hex_92.hex_4d.Thm_P2M_GlobalTheory_SmallThetaModules_exists_thetaMap__b4bd8d6464f6
-- name    : P2M_GlobalTheory_SmallThetaModules_exists_thetaMap__b4bd8d6464f6
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T07:49:38.954645+00:00
-- url     : https://prove2.me/theorems/924dba26-cd88-595b-bfcd-439b1434656a
-- title:
--   P2 M Global Theory Small Theta Modules exists theta Map  b4bd8d6464f6: P2 M Global Theory Small Theta Modules exists theta Map  b4bd8d6464f6
-- statement:
--   The P2 M Global Theory Small Theta Modules exists theta Map  b4bd8d6464f6 construction uses the P2 M Global Theory Small Theta Modules exists theta Map  b4bd8d6464f6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NotForallNonemptyLocP.lean#L158-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NotForallNonemptyLocP.lean#L158-L167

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

theorem P2M_GlobalTheory_SmallThetaModules_exists_thetaMap__b4bd8d6464f6 (L : LocW D X) (V W : HS D) (χ₁ χ₂ : X.Chr) (v : Pl D) {N : Type} [AddCommGroup N]
    [Module ℂ N] (σ : Representation ℂ (L.Hloc W v) N) :
    ∃ p : L.SchL V W v →ₗ[ℂ] N, IsThetaMap L V W χ₁ χ₂ v σ p ∧
      ((∃ f, f ≠ 0 ∧ IsThetaMap L V W χ₁ χ₂ v σ f) → p ≠ 0) ∧
      ((∃ f, IsThetaMap L V W χ₁ χ₂ v σ f ∧ f (L.vac V W v) ≠ 0) → p (L.vac V W v) ≠ 0) := by sorry

alias «GlobalTheory».«SmallThetaModules».«exists_thetaMap'» := P2M_GlobalTheory_SmallThetaModules_exists_thetaMap__b4bd8d6464f6
