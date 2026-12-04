-- Prove2me | Theorems.hex_c3.hex_a3.Thm_GlobalTheory_TrUnitLat_coordEquiv_apply
-- name    : GlobalTheory.TrUnitLat.coordEquiv_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:19:32.235408+00:00
-- url     : https://prove2.me/theorems/c3a3e27a-cede-500f-a4b4-478d7d4cb42b
-- title:
--   Tr Unit Lat: coord Equiv apply
-- statement:
--   The Tr Unit Lat construction uses the coord Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CoordEquivApply.lean#L77-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CoordEquivApply.lean#L77-L77

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_93.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoordEquivApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory GlobalTheory.TrUnitLat
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ} (P : PPol σ r)
variable (k : Type) [CommRing k] [Algebra F k]

theorem GlobalTheory.TrUnitLat.coordEquiv_apply (y : k ⊗[F] Fld P) (i : Fin r) : coordEquiv P k y i = coordF P k i y := by sorry
