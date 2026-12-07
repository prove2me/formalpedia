-- Prove2me | Theorems.hex_67.hex_f3.Thm_GlobalTheory_CompanionTheory_LFPsi_inn_uni
-- name    : GlobalTheory.CompanionTheory.LFPsi.inn_uni
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:05:34.394193+00:00
-- url     : https://prove2.me/theorems/67f34484-02ae-55f5-9430-43ae3f5e5f04
-- title:
--   LFPsi: inn uni
-- statement:
--   The LFPsi construction uses the inn uni property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalWhittakerCharacter.lean#L67-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalWhittakerCharacter.lean#L67-L88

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

theorem GlobalTheory.CompanionTheory.LFPsi.inn_uni (ψ : AddChar F Circle) (Φ : Matrix (Fin 2) (Fin 3) F → ℂ) (h : GL (Fin 2) F)
    (a y z : F) (g : GL (Fin 3) F) :
    inn ψ Φ h (uni a y z * g) = (ψ z : ℂ) * inn ψ Φ (h * uni2 a) g := by sorry
