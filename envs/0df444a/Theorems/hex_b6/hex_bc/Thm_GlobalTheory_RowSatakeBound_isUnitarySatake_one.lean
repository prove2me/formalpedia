-- Prove2me | Theorems.hex_b6.hex_bc.Thm_GlobalTheory_RowSatakeBound_isUnitarySatake_one
-- name    : GlobalTheory.RowSatakeBound.isUnitarySatake_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:58:02.271328+00:00
-- url     : https://prove2.me/theorems/b6bc21c7-988b-501c-b600-f6e5a1fef97b
-- title:
--   Row Satake Bound: is Unitary Satake one
-- statement:
--   The Row Satake Bound construction uses the is Unitary Satake one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RpowNegLeNormOfComponent.lean#L31-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RpowNegLeNormOfComponent.lean#L31-L45

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_42.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeSplitOne
import Definitions.hex_b0.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FiniteResidueFieldPadicInt
import Definitions.hex_4d.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SatakeBoundOfIsometricSphericalGLStatement
import Definitions.hex_a0.hex_17.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_SmallRowEigenvalues
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RpowNegLeNormOfComponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RowSatakeBound
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions.N GlobalTheory.LatHecke
variable (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Finite (IsLocalRing.ResidueField O)] [Field K] [Algebra O K] [IsFractionRing O K]

theorem GlobalTheory.RowSatakeBound.isUnitarySatake_one : IsUnitarySatake O K 1 {1} := by sorry
