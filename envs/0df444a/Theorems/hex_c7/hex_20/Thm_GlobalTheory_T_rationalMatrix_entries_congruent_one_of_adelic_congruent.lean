-- Prove2me | Theorems.hex_c7.hex_20.Thm_GlobalTheory_T_rationalMatrix_entries_congruent_one_of_adelic_congruent
-- name    : GlobalTheory.T.rationalMatrix_entries_congruent_one_of_adelic_congruent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:14:16.845488+00:00
-- url     : https://prove2.me/theorems/c720afb6-6a49-5180-b840-f40929d55720
-- title:
--   T: rational Matrix entries congruent one of adelic congruent
-- statement:
--   The T construction uses the rational Matrix entries congruent one of adelic congruent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RationalMatrixEntriesCongruentOneOfAdelicCongrueStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RationalMatrixEntriesCongruentOneOfAdelicCongrueStatement.lean#L10-L11

import Mathlib
import Definitions.hex_4b.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RationalMatrixEntriesCongruentOneOfAdelicCongrue
import Mathlib
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwistEmptyOfChartsEx
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralExtensionFiniteAdelesBasicProperties
import Definitions.hex_c3.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RationalMatrixEntriesCongruentOneOfAdelicCongrueStatement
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

theorem GlobalTheory.T.rationalMatrix_entries_congruent_one_of_adelic_congruent : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (Q : HeightOneSpectrum (𝓞 E)) (n N : ℕ) (g : GL (Fin N) E), GlobalTheory.TwU.CongAt (F := F) Q n (GlobalTheory.TwU.ratA F g) → ∀ a b : Fin N, Formalism.L2.Col.IntAt Q ((((Formalism.L2.Col.qOf Q : ℕ) : E) ^ n)⁻¹ * ((g : Matrix (Fin N) (Fin N) E) a b - (1 : Matrix (Fin N) (Fin N) E) a b)) := by sorry
