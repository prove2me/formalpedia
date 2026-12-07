-- Prove2me | Theorems.hex_4a.hex_13.Thm_GlobalTheory_CompanionTheory_GIntIw_exists_zpow_mul_ord_zero
-- name    : GlobalTheory.CompanionTheory.GIntIw.exists_zpow_mul_ord_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:10:09.549863+00:00
-- url     : https://prove2.me/theorems/4a13b2ba-b267-566d-a78d-7acb8f4033fa
-- title:
--   GInt Iw: exists zpow mul ord zero
-- statement:
--   The GInt Iw construction uses the exists zpow mul ord zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaDecompositionGlTwoHolds.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaDecompositionGlTwoHolds.lean#L14-L19

import Mathlib
import Definitions.hex_10.hex_91.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_GTorus
import Definitions.hex_a4.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformTorusVanishing
import Definitions.hex_30.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaDecompositionGlTwoHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GIntIw
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.GIntIw.exists_zpow_mul_ord_zero (a : Fˣ) :
    ∃ (m : ℤ) (e : Fˣ), ord (e : F) = 0 ∧ a = unifUnit F ^ m * e := by sorry
