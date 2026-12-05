-- Prove2me | Theorems.hex_62.hex_94.Thm_P2M_GlobalTheory_GeoTie_ReadExt_vV_pow__b8cbfa16f963
-- name    : P2M_GlobalTheory_GeoTie_ReadExt_vV_pow__b8cbfa16f963
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:13:28.441642+00:00
-- url     : https://prove2.me/theorems/629489b3-7ed7-58ac-8cb3-e5b5885c5527
-- title:
--   P2 M Global Theory Geo Tie Read Ext v V pow  b8cbfa16f963: P2 M Global Theory Geo Tie Read Ext v V pow  b8cbfa16f963
-- statement:
--   The P2 M Global Theory Geo Tie Read Ext v V pow  b8cbfa16f963 construction uses the P2 M Global Theory Geo Tie Read Ext v V pow  b8cbfa16f963 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCDVRFractionFieldReadingInCpFiniteExtension.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCDVRFractionFieldReadingInCpFiniteExtension.lean#L33-L34

import Mathlib
import Definitions.hex_0e.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NatCastMemPlaceAt
import Definitions.hex_aa.hex_d7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckeValueIntegrality
import Definitions.hex_fb.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_GaloisEquivariantKeyFunction
import Definitions.hex_ac.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteAndIntegral
import Definitions.hex_17.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCDVRFractionFieldReadingInCpFiniteExtension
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

theorem P2M_GlobalTheory_GeoTie_ReadExt_vV_pow__b8cbfa16f963 {x : K} (n : ℕ) : vV V (x ^ n) = n * vV V x := by sorry

alias «GlobalTheory».«GeoTie».«ReadExt».«vV_pow'» := P2M_GlobalTheory_GeoTie_ReadExt_vV_pow__b8cbfa16f963
