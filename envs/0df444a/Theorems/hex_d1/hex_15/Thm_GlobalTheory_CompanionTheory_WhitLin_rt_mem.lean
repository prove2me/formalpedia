-- Prove2me | Theorems.hex_d1.hex_15.Thm_GlobalTheory_CompanionTheory_WhitLin_rt_mem
-- name    : GlobalTheory.CompanionTheory.WhitLin.rt_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:05:09.693743+00:00
-- url     : https://prove2.me/theorems/d115829e-4175-5ee2-a646-99f0ab69bdc6
-- title:
--   Whit Lin: rt mem
-- statement:
--   The Whit Lin construction uses the rt mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerLinearity.lean#L11-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerLinearity.lean#L11-L24

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_f1.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLinearity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2 GodementSectionLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitLin
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.WhitLin.rt_mem {φ : (Fin 2 → F) → ℂ} (hφ : φ ∈ schwartzBruhat2 F) (g : GL (Fin 2) F) :
    rt φ g ∈ schwartzBruhat2 F := by sorry
