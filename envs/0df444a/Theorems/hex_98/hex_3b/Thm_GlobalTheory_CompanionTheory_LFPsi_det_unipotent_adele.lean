-- Prove2me | Theorems.hex_98.hex_3b.Thm_GlobalTheory_CompanionTheory_LFPsi_det_unipotent_adele
-- name    : GlobalTheory.CompanionTheory.LFPsi.det_unipotent_adele
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:05:38.776758+00:00
-- url     : https://prove2.me/theorems/983b3897-1da6-573b-be38-38b387e5f3ac
-- title:
--   LFPsi: det unipotent adele
-- statement:
--   The LFPsi construction uses the det unipotent adele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalWhittakerCharacter.lean#L94-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalWhittakerCharacter.lean#L94-L96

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

theorem GlobalTheory.CompanionTheory.LFPsi.det_unipotent_adele (a : F) : GeneralLinearGroup.det (uni2 a : GL (Fin 2) F) = 1 := by sorry
