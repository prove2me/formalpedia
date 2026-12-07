-- Prove2me | Theorems.hex_89.hex_7a.Thm_GlobalTheory_CompanionTheory_LFPsi_unipotent_inv_eq_neg
-- name    : GlobalTheory.CompanionTheory.LFPsi.unipotent_inv_eq_neg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:06:42.024618+00:00
-- url     : https://prove2.me/theorems/897ade23-807f-5d69-8449-c42ca4431612
-- title:
--   LFPsi: unipotent inv eq neg
-- statement:
--   The LFPsi construction uses the unipotent inv eq neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalWhittakerCharacter.lean#L98-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalWhittakerCharacter.lean#L98-L100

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

theorem GlobalTheory.CompanionTheory.LFPsi.unipotent_inv_eq_neg (a : F) : (uni2 a : GL (Fin 2) F)⁻¹ = uni2 (-a) := by sorry
