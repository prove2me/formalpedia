-- Prove2me | Theorems.hex_8e.hex_3e.Thm_GlobalTheory_AutQuotCompare_sigmaCompact_inf
-- name    : GlobalTheory.AutQuotCompare.sigmaCompact_inf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:26:24.896914+00:00
-- url     : https://prove2.me/theorems/8e3ec7b5-1b9b-5fc2-b252-56a4735dc732
-- title:
--   Aut Quot Compare: sigma Compact inf
-- statement:
--   The Aut Quot Compare construction uses the sigma Compact inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/QuotientMeasureEqChosenProbability.lean#L197-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/QuotientMeasureEqChosenProbability.lean#L197-L206

import Mathlib
import Definitions.hex_aa.hex_64.Def_Formalism_LocalToGlobal_ProjectiveLattices_VolProofs
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_38.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_AdelicQuotientMeasure
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_15.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_InfAdeleTensorBijective
import Definitions.hex_b2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_QuotientMeasureEqChosenProbability
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField GlobalTheory.IndefiniteRowSideFullHecke.AdelicQuotientClasses
open scoped ENNReal NNReal Pointwise Classical
open GlobalTheory GlobalTheory.AutQuotCompare
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
variable (E : Type) [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.AutQuotCompare.sigmaCompact_inf (F : Type) [Field F] [NumberField F] [Algebra F E] : SigmaCompactSpace (Ainf F ⊗[F] E) := by sorry
