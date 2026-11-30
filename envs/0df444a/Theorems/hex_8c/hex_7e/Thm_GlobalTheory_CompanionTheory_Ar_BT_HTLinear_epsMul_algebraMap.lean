-- Prove2me | Theorems.hex_8c.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_BT_HTLinear_epsMul_algebraMap
-- name    : GlobalTheory.CompanionTheory.Ar.BT.HTLinear.epsMul_algebraMap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:51:48.843418+00:00
-- url     : https://prove2.me/theorems/8c7eb2fb-d1d1-5b41-99c8-a102caa19c70
-- title:
--   HTLinear: eps Mul algebra Map
-- statement:
--   The HTLinear construction uses the eps Mul algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CharacterSectionTangentFunctional.lean#L78-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CharacterSectionTangentFunctional.lean#L78-L79

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_cc.hex_7f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HasValues
import Definitions.hex_e0.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueTangentDualNumberStatement
import Definitions.hex_b4.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharacterSectionMultiplicativeStatement
import Definitions.hex_74.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharacterSectionTangentFunctional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.HTLinear
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T]
variable {A : Type} [CommRing A] (π : R →+* A)

theorem GlobalTheory.CompanionTheory.Ar.BT.HTLinear.epsMul_algebraMap (c : A) : (epsMul c).comp (algebraMap A (DualNumber A)) = algebraMap A (DualNumber A) := by sorry
