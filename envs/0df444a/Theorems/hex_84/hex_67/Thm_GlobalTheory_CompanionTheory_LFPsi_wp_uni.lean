-- Prove2me | Theorems.hex_84.hex_67.Thm_GlobalTheory_CompanionTheory_LFPsi_wp_uni
-- name    : GlobalTheory.CompanionTheory.LFPsi.wp_uni
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:06:39.544488+00:00
-- url     : https://prove2.me/theorems/84678878-7164-526a-8084-3bd83bdb17de
-- title:
--   LFPsi: wp uni
-- statement:
--   The LFPsi construction uses the wp uni property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalWhittakerCharacter.lean#L102-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalWhittakerCharacter.lean#L102-L130

import Mathlib
import Definitions.hex_20.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_SSmoothW
import Definitions.hex_dc.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalWhittakerCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFPsi
open Ad3 Ad3.LFS
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.LFPsi.wp_uni (ψ : AddChar F Circle) (W' : GL (Fin 2) F → ℂ) (Φ : Matrix (Fin 2) (Fin 3) F → ℂ)
    (hpsi : ∀ x g, W' (uni2 x * g) = (ψ x : ℂ) * W' g) (a y z : F) (g : GL (Fin 3) F) :
    Wp ψ W' Φ (uni a y z * g) = (ψ (a + z) : ℂ) * Wp ψ W' Φ g := by sorry
