-- Prove2me | Theorems.hex_c2.hex_3b.Thm_GlobalTheory_CompanionTheory_IwasawaShell_mem_integer_of_modulus_le
-- name    : GlobalTheory.CompanionTheory.IwasawaShell.mem_integer_of_modulus_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:17:29.596152+00:00
-- url     : https://prove2.me/theorems/c23bd688-1ada-5e27-a8d6-e6e571b76670
-- title:
--   Iwasawa Shell: mem integer of modulus le
-- statement:
--   The Iwasawa Shell construction uses the mem integer of modulus le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaRegionMeasureBound.lean#L34-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaRegionMeasureBound.lean#L34-L43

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

theorem GlobalTheory.CompanionTheory.IwasawaShell.mem_integer_of_modulus_le (k : ℤ) {x : F}
    (hx : (modulus x : ℝ) ≤ (residueCard F : ℝ) ^ k) :
    (((unifUnit F) ^ k : Fˣ) : F) * x ∈ 𝒪[F] := by sorry
