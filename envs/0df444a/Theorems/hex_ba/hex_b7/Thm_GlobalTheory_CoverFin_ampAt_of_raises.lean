-- Prove2me | Theorems.hex_ba.hex_b7.Thm_GlobalTheory_CoverFin_ampAt_of_raises
-- name    : GlobalTheory.CoverFin.ampAt_of_raises
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T07:08:30.422007+00:00
-- url     : https://prove2.me/theorems/bab76161-a26c-5e84-971b-df879bbc84e9
-- title:
--   Cover Fin: amp At of raises
-- statement:
--   The Cover Fin construction uses the amp At of raises property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFiniteAmpleCoverLevels.lean#L35-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFiniteAmpleCoverLevels.lean#L35-L90

import Mathlib
import Definitions.hex_43.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HomExtNormalSt
import Definitions.hex_f3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGlobalModelOfLocalModels
import Definitions.hex_a0.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLocalModelSystemAmpleFramesFullLevelStatement
import Definitions.hex_d4.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RaisedModelFiniteCoverAmpleFrames
import Definitions.hex_ab.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LocalModelSystemTransitionSiegelClausesStatement
import Definitions.hex_d7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelStructureConditionsAndSplitFibresStatement
import Definitions.hex_a5.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModelDominatedOfMapToBaseModelStatement
import Definitions.hex_4a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsNormalModelAboveFiniteCoverStatement
import Definitions.hex_82.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModuliSchemeLevelMapsHeckePointsStatement
import Definitions.hex_75.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFullLevelAmpleModelOfSemistableReductionStatement
import Definitions.hex_d7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SemistableReductionPpavPadicFieldStatement
import Definitions.hex_9d.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HomExtensionSemiAbelianDiscreteValuationRing
import Definitions.hex_e2.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHoldStatement
import Definitions.hex_91.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_N3OfN2OneModel
import Definitions.hex_dd.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FourthClauseHolds
import Definitions.hex_2d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoefficientFieldIntegersDedekindFractionField
import Definitions.hex_39.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PrimeToPartLevelExistsUniqueMono
import Definitions.hex_a5.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDedFracLocalizationAwayStatement
import Definitions.hex_39.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInclusionLocalizationReflexStatement
import Definitions.hex_f1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ModelInclusionLevelChangeStatement
import Definitions.hex_e4.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseModelLevelChangeStatement
import Definitions.hex_a5.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAmpleCoverLevels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
open GlobalTheory.ZM
open GlobalTheory.Toroidal GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.TorRef IsLocalRing
open GlobalTheory GlobalTheory.CoverFin
open GlobalTheory.RaisedAmple

theorem GlobalTheory.CoverFin.ampAt_of_raises : Out.Laws → Out.Laws2 → Out.Laws3 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l) (n N k : ℕ) (T : Top Xo n N), ToroidalLevelCompatibility (H := H) (D := D) → ∀ (l₀ l : Level H) (B : BaseModel T l₀) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model (Xo l) c β), n.Prime → Odd n → (∃ e, N = n ^ e) → IsUnit (n : O) → l₀.Dvd l → IsDedFrac β → Raises B Y → Nonempty (GlobalTheory.LN.AmpFrames T.t.G T.t.PP.L ((n ^ k) ^ 2)) → GlobalTheory.TorRef.AmpAt Y (n ^ k) := by sorry
