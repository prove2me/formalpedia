-- Prove2me | Theorems.hex_7a.hex_32.Thm_GlobalTheory_CompanionTheory_IwasawaShell_uni2_mul_uni2_eq_uni2_add
-- name    : GlobalTheory.CompanionTheory.IwasawaShell.uni2_mul_uni2_eq_uni2_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:17:29.88718+00:00
-- url     : https://prove2.me/theorems/7a325534-3ad6-5667-acac-e4d969f9ff1f
-- title:
--   Iwasawa Shell: uni2 mul uni2 eq uni2 add
-- statement:
--   The Iwasawa Shell construction uses the uni2 mul uni2 eq uni2 add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaRegionMeasureBound.lean#L45-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaRegionMeasureBound.lean#L45-L49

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

theorem GlobalTheory.CompanionTheory.IwasawaShell.uni2_mul_uni2_eq_uni2_add (x y : F) : Ad3.uni2 x * Ad3.uni2 y = Ad3.uni2 (x + y) := by sorry
