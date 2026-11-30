-- Prove2me | Theorems.hex_91.hex_d8.Thm_GlobalTheory_Count_FirstLayer_inNil_sub
-- name    : GlobalTheory.Count.FirstLayer.inNil_sub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:35:17.236027+00:00
-- url     : https://prove2.me/theorems/91d898b8-e3dc-5f1d-bd40-4086ba7249c7
-- title:
--   First Layer: in Nil sub
-- statement:
--   The First Layer construction uses the in Nil sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NilradicalFirstLayerCoveringRadiusLe.lean#L17-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NilradicalFirstLayerCoveringRadiusLe.lean#L17-L40

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_aa.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_CenteredPerpendicularSets
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_af.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsStabilizerNilradicalIntegralLiftOfOrthogonStatement
import Definitions.hex_d3.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsStabilizerNilradicalLiftOfIsotropicStatement
import Definitions.hex_a2.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ComplexSpanAtRealPlaceAutPointLatticePropertiesStatement
import Definitions.hex_04.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SubquotientCoveringRadiusRealPlacesStatement
import Definitions.hex_a1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalCanonicalFiltrationStepsAutPointStatement
import Definitions.hex_38.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualPropertiesStatement
import Definitions.hex_77.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NilradicalFirstLayerCoveringRadiusLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count GlobalTheory.IndefiniteRowSideFullHecke.CenteredPerpendicularSets Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField Finset
noncomputable section
open GlobalTheory GlobalTheory.Count GlobalTheory.Count.FirstLayer

theorem GlobalTheory.Count.FirstLayer.inNil_sub {A : Type} [CommRing A] {n : ℕ} (s : A →+* A) (J : Matrix (Fin n) (Fin n) A)
    (W : Submodule A (Fin n → A)) (Y Y' : Matrix (Fin n) (Fin n) A)
    (h : InNil s J W Y) (h' : InNil s J W Y') : InNil s J W (Y - Y') := by sorry
