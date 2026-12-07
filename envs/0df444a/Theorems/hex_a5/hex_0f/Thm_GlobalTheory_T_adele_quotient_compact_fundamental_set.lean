-- Prove2me | Theorems.hex_a5.hex_0f.Thm_GlobalTheory_T_adele_quotient_compact_fundamental_set
-- name    : GlobalTheory.T.adele_quotient_compact_fundamental_set
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:32:15.031467+00:00
-- url     : https://prove2.me/theorems/a50f0d98-57e0-5f97-886d-6da1493c9586
-- title:
--   T: adele quotient compact fundamental set
-- statement:
--   The T construction uses the adele quotient compact fundamental set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdeleQuotientCompactFundamentalSetStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdeleQuotientCompactFundamentalSetStatement.lean#L13-L14

import Mathlib
import Definitions.hex_b5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleQuotientCompactFundamentalSet
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NmatMulVec
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_ff.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleQuotientCompactFundamentalSetStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnipMass
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adele_quotient_compact_fundamental_set : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E], ∃ K : Set (AE F E), IsCompact K ∧ ∀ a : AE F E, ∃ e : E, a - inclR (F := F) (AF F) e ∈ K := by sorry
