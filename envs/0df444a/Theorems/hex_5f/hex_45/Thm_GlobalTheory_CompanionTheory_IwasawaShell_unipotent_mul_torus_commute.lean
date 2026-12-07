-- Prove2me | Theorems.hex_5f.hex_45.Thm_GlobalTheory_CompanionTheory_IwasawaShell_unipotent_mul_torus_commute
-- name    : GlobalTheory.CompanionTheory.IwasawaShell.unipotent_mul_torus_commute
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:17:30.556176+00:00
-- url     : https://prove2.me/theorems/5f457a17-f183-54ca-a0a9-a1635dc02543
-- title:
--   Iwasawa Shell: unipotent mul torus commute
-- statement:
--   The Iwasawa Shell construction uses the unipotent mul torus commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaRegionMeasureBound.lean#L61-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaRegionMeasureBound.lean#L61-L68

import Mathlib
import Definitions.hex_10.hex_91.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_GTorus
import Definitions.hex_2b.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceSubgroupCosetDecomposition
import Definitions.hex_55.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaRegionMeasureBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwasawaShell
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.IwasawaShell.unipotent_mul_torus_commute (α β : Fˣ) (x : F) :
    Ad3.uni2 x * Ad3.dg2 α β = Ad3.dg2 α β * Ad3.uni2 ((α : F)⁻¹ * β * x) := by sorry
