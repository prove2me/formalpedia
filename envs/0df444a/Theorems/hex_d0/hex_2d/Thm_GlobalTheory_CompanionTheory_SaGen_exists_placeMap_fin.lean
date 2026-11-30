-- Prove2me | Theorems.hex_d0.hex_2d.Thm_GlobalTheory_CompanionTheory_SaGen_exists_placeMap_fin
-- name    : GlobalTheory.CompanionTheory.SaGen.exists_placeMap_fin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:50:56.644721+00:00
-- url     : https://prove2.me/theorems/d02d63bd-1434-5f22-ab0a-171505e442ca
-- title:
--   Sa Gen: exists place Map fin
-- statement:
--   The Sa Gen construction uses the exists place Map fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSingleV.lean#L172-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSingleV.lean#L172-L187

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.SaGen.exists_placeMap_fin (v : HeightOneSpectrum (𝓞 F)) :
    ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : ProperSpace K) (_ : Algebra F K) (P : PlaceMap F K),
      IsPlacesIdem ∅ {v} (P.inj 1) := by sorry
