-- Prove2me | Theorems.hex_c9.hex_da.Thm_GlobalTheory_T_adelicMatrixCongruentOneAtPrime_mul_of_both
-- name    : GlobalTheory.T.adelicMatrixCongruentOneAtPrime_mul_of_both
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:22:15.555507+00:00
-- url     : https://prove2.me/theorems/c9da2a2c-ea7d-51cb-af61-db2e49f12b2e
-- title:
--   T: adelic Matrix Congruent One At Prime mul of both
-- statement:
--   The T construction uses the adelic Matrix Congruent One At Prime mul of both property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicMatrixCongruentOneAtPrimeMulOfBothStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicMatrixCongruentOneAtPrimeMulOfBothStatement.lean#L10-L11

import Mathlib
import Definitions.hex_4b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicMatrixCongruentOneAtPrimeMulOfBoth
import Mathlib
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwistEmptyOfChartsEx
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralExtensionFiniteAdelesBasicProperties
import Definitions.hex_ca.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicMatrixCongruentOneAtPrimeMulOfBothStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adelicMatrixCongruentOneAtPrime_mul_of_both : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (Q : HeightOneSpectrum (𝓞 E)) (n N : ℕ) (k k' : GL (Fin N) (TensorProduct F E (FiniteAdeleRing (𝓞 F) F))), GlobalTheory.TwU.CongAt Q n k → GlobalTheory.TwU.CongAt Q n k' → GlobalTheory.TwU.CongAt Q n (k * k') := by sorry
