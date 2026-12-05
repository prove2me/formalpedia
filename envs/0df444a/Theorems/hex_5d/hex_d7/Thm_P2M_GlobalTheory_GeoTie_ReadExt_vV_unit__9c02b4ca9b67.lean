-- Prove2me | Theorems.hex_5d.hex_d7.Thm_P2M_GlobalTheory_GeoTie_ReadExt_vV_unit__9c02b4ca9b67
-- name    : P2M_GlobalTheory_GeoTie_ReadExt_vV_unit__9c02b4ca9b67
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:14:26.292884+00:00
-- url     : https://prove2.me/theorems/5dd7d6b5-d75d-5333-b7be-06d7e64ec973
-- title:
--   P2 M Global Theory Geo Tie Read Ext v V unit  9c02b4ca9b67: P2 M Global Theory Geo Tie Read Ext v V unit  9c02b4ca9b67
-- statement:
--   The P2 M Global Theory Geo Tie Read Ext v V unit  9c02b4ca9b67 construction uses the P2 M Global Theory Geo Tie Read Ext v V unit  9c02b4ca9b67 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCDVRFractionFieldReadingInCpFiniteExtension.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCDVRFractionFieldReadingInCpFiniteExtension.lean#L21-L25

import Mathlib
import Definitions.hex_0e.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NatCastMemPlaceAt
import Definitions.hex_aa.hex_d7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckeValueIntegrality
import Definitions.hex_fb.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_GaloisEquivariantKeyFunction
import Definitions.hex_ac.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteAndIntegral
import Definitions.hex_17.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCDVRFractionFieldReadingInCpFiniteExtension
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Pj GlobalTheory.GeoTie GlobalTheory.GoodPts
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GeoTie GlobalTheory.GeoTie.ReadExt
open Classical
variable {V K : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K] [Algebra V K]
  [IsFractionRing V K]

theorem P2M_GlobalTheory_GeoTie_ReadExt_vV_unit__9c02b4ca9b67 (u : Vˣ) : vV V (algebraMap V K u) = 0 := by sorry

alias «GlobalTheory».«GeoTie».«ReadExt».«vV_unit'» := P2M_GlobalTheory_GeoTie_ReadExt_vV_unit__9c02b4ca9b67
