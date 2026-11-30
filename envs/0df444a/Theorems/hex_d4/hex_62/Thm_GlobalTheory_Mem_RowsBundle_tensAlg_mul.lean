-- Prove2me | Theorems.hex_d4.hex_62.Thm_GlobalTheory_Mem_RowsBundle_tensAlg_mul
-- name    : GlobalTheory.Mem.RowsBundle.tensAlg_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:50:44.947083+00:00
-- url     : https://prove2.me/theorems/d462092c-120c-5825-b662-d3d00733f766
-- title:
--   Rows Bundle: tens Alg mul
-- statement:
--   The Rows Bundle construction uses the tens Alg mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCountData.lean#L176-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCountData.lean#L176-L182

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_06.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeStabiliserIsCompactIsOpen
import Definitions.hex_ac.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutomorphicInstanceExistsFundamentalDomain
import Definitions.hex_0c.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRightTranslation
import Definitions.hex_0c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsWeakIntegralOfStronglyContinuous
import Definitions.hex_e8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCompleteDense
import Definitions.hex_20.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CharFnLocallyConstant
import Definitions.hex_73.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCountData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S GlobalTheory.RowLev GlobalTheory.RowLev.Inhab NumberField Matrix
open scoped InnerProductSpace ComplexOrder Classical
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.RowsBundle
variable {ι : Type} [Fintype ι] {G : ι → Type} [∀ i, Group (G i)] [∀ i, Finite (G i)]

theorem GlobalTheory.Mem.RowsBundle.tensAlg_mul (a b : ∀ i, MonoidAlgebra ℂ (G i)) : tensAlg a * tensAlg b = tensAlg fun i => a i * b i := by sorry
