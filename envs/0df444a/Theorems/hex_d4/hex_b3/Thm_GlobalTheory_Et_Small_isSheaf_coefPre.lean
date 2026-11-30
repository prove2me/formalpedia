-- Prove2me | Theorems.hex_d4.hex_b3.Thm_GlobalTheory_Et_Small_isSheaf_coefPre
-- name    : GlobalTheory.Et.Small.isSheaf_coefPre
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:50:18.519933+00:00
-- url     : https://prove2.me/theorems/d4b3d8cb-9df6-4183-b32b-95f36c615628
-- title:
--   Small: is Sheaf coef Pre
-- statement:
--   The Small construction uses the is Sheaf coef Pre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NonemptyEquivEllAdicCohomology.lean#L232-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NonemptyEquivEllAdicCohomology.lean#L232-L237

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_20.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NonemptyEquivEllAdicCohomology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
open GlobalTheory GlobalTheory.Et GlobalTheory.Et.Small
universe w w' v₁ v₂ v₃ u₁ u₂ u₃
variable (R : Type) [CommRing R]
variable [TopologicalSpace R] [IsTopologicalRing R]

theorem GlobalTheory.Et.Small.isSheaf_coefPre : Presheaf.IsSheaf Scheme.proetaleTopology.{0} (coefPre R) := by sorry
