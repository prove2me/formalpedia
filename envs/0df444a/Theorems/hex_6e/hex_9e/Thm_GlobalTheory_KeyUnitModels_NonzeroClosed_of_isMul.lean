-- Prove2me | Theorems.hex_6e.hex_9e.Thm_GlobalTheory_KeyUnitModels_NonzeroClosed_of_isMul
-- name    : GlobalTheory.KeyUnitModels.NonzeroClosed.of_isMul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T16:03:30.121829+00:00
-- url     : https://prove2.me/theorems/6e9ea00b-c277-5aa9-9eaf-3a6caaa2e8ab
-- title:
--   Nonzero Closed: of is Mul
-- statement:
--   The Nonzero Closed construction uses the of is Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalisedModelUniformisationBaseChange.lean#L142-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalisedModelUniformisationBaseChange.lean#L142-L154

import Mathlib
import Definitions.hex_c3.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FibreFramesOnModels
import Definitions.hex_b3.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PushInvertibleModelOfIso
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_3d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModelBaseChangeOverring
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_42.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsSecPullNonzeroOnFibres
import Definitions.hex_ab.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalisedModelUniformisationBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KeyUnitModels
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.FibreFramesOnModels
open IsLocalRing ReciprocityTheory.ChartRestriction.G.H1 Formalism.L2.Pj
variable {V K : Type} [CommRing V] [Field K] [Algebra V K]

theorem GlobalTheory.KeyUnitModels.NonzeroClosed.of_isMul [IsLocalRing V] {X : Over (Sp V)} {L : LB X.left} {θ σ : L.Sec} {a : V}
    (h : IsMul (X := X) σ a θ) (hσ : NonzeroClosed (X := X) σ) : IsUnit a ∧ NonzeroClosed (X := X) θ := by sorry
