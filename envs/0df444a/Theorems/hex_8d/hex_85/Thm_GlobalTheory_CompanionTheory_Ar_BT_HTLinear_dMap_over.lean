-- Prove2me | Theorems.hex_8d.hex_85.Thm_GlobalTheory_CompanionTheory_Ar_BT_HTLinear_dMap_over
-- name    : GlobalTheory.CompanionTheory.Ar.BT.HTLinear.dMap_over
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:53:07.650528+00:00
-- url     : https://prove2.me/theorems/8d8550b1-238b-456d-af13-19fc443a26cd
-- title:
--   HTLinear: d Map over
-- statement:
--   The HTLinear construction uses the d Map over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CharacterSectionTangentFunctional.lean#L69-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CharacterSectionTangentFunctional.lean#L69-L72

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

theorem GlobalTheory.CompanionTheory.Ar.BT.HTLinear.dMap_over : dMap π ≫ Spec.map (CommRingCat.ofHom (algebraMap R (DualNumber R))) = qMap π := by sorry
