-- Prove2me | Theorems.hex_a9.hex_18.Thm_GlobalTheory_BasicOpenLocalExtension_isIso_restrict
-- name    : GlobalTheory.BasicOpenLocalExtension.isIso_restrict
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T05:33:03.657005+00:00
-- url     : https://prove2.me/theorems/a9181816-1632-5e62-bb41-5f56fc09ec1c
-- title:
--   Basic Open Local Extension: is Iso restrict
-- statement:
--   The Basic Open Local Extension construction uses the is Iso restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemBasicOpenOfMemClosure.lean#L42-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemBasicOpenOfMemClosure.lean#L42-L55

import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_b0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemBasicOpenOfMemClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open GlobalTheory GlobalTheory.BasicOpenLocalExtension

theorem GlobalTheory.BasicOpenLocalExtension.isIso_restrict {X Y : Scheme.{0}} [IsReduced Y] (π : Y ⟶ X) [IsSeparated π] (U : X.Opens)
    (j : U.toScheme ⟶ Y) [IsDominant j] (hj : j ≫ π = U.ι) : IsIso (π ∣_ U) := by sorry
