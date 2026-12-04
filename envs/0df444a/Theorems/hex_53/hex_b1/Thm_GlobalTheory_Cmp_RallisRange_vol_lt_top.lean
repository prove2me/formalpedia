-- Prove2me | Theorems.hex_53.hex_b1.Thm_GlobalTheory_Cmp_RallisRange_vol_lt_top
-- name    : GlobalTheory.Cmp.RallisRange.vol_lt_top
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:07:57.534547+00:00
-- url     : https://prove2.me/theorems/53b1dd2b-f928-5e87-8b5d-de334c4dd5b9
-- title:
--   Rallis Range: vol lt top
-- statement:
--   The Rallis Range construction uses the vol lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RallisConvIffInnerProduct.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RallisConvIffInnerProduct.lean#L28-L30

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_e0.hex_66.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RallisInnerProductFormula
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_8d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteVolumeAdelicUnitaryQuotient
import Definitions.hex_99.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMulConjSelf
import Definitions.hex_f0.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RallisConvIffInnerProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.RawLift GlobalTheory.IndefiniteRowSideFullHecke.RallisInnerProductFormula
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Cmp GlobalTheory.Cmp.RallisRange
variable {D : D7} {V W : HSp D}

theorem GlobalTheory.Cmp.RallisRange.vol_lt_top (V : HSp D) {ν : Measure (GA D V)} {𝓗 : Set (GA D V)} (hν : ν.IsHaarMeasure)
    (h : IsFundamentalDomain (GQ V) 𝓗 ν) : ν 𝓗 < ⊤ := by sorry
