-- Prove2me | Theorems.hex_93.hex_ab.Thm_GlobalTheory_CompanionTheory_WhNe_modulus_eq_one_of_mem
-- name    : GlobalTheory.CompanionTheory.WhNe.modulus_eq_one_of_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:38.348659+00:00
-- url     : https://prove2.me/theorems/93aba8c4-6e66-5f35-8de8-b3ec0b4c381b
-- title:
--   Wh Ne: modulus eq one of mem
-- statement:
--   The Wh Ne construction uses the modulus eq one of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerNonvanishing.lean#L64-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerNonvanishing.lean#L64-L67

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_4c.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerNonvanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhNe
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.WhNe.modulus_eq_one_of_mem {n : ℕ} {h : Fˣ} (hh : h ∈ unitFiltrationUnits F n) :
    modulus (h : F) = 1 := by sorry
