-- Prove2me | Theorems.hex_c9.hex_25.Thm_GlobalTheory_ExportSeries_Model_exists_split_off
-- name    : GlobalTheory.ExportSeries.Model.exists_split_off
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:59:07.613846+00:00
-- url     : https://prove2.me/theorems/c92561e2-d53d-5555-b59e-996bc4454412
-- title:
--   Model: exists split off
-- statement:
--   The Model construction uses the exists split off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/UnivCoefNeZero.lean#L258-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/UnivCoefNeZero.lean#L258-L331

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
import Definitions.hex_8f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfOpenCompact
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_97.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchrodingerIntertwinerInjectiveSchwartzBruhat
import Definitions.hex_55.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonvanishingFiniteDatumDefiniteLift
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
import Definitions.hex_21.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivCoefNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Links (PolF)
open scoped TensorProduct ComplexOrder
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.ExportSeries GlobalTheory.ExportSeries.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D}
open GlobalTheory.AdelicLatMove GlobalTheory.PlaceVec GlobalTheory.AdjDatumNe
open GlobalTheory.IdemSupport

theorem GlobalTheory.ExportSeries.Model.exists_split_off (D : D7) (R : Finset (Pl D.host.E)) :
    ∃ (P : Pl D.host.E) (p : ℕ), SplitSet {P} ∧ (p : 𝓞 D.host.E) ∈ P.asIdeal ∧ ∀ Q ∈ R, (p : 𝓞 D.host.E) ∉ Q.asIdeal := by sorry
