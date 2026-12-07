-- Prove2me | Theorems.hex_67.hex_b2.Thm_GlobalTheory_KerConjMean_pairStdK
-- name    : GlobalTheory.KerConjMean.pairStdK
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:09:33.027485+00:00
-- url     : https://prove2.me/theorems/67b226b9-f24d-5aeb-8fe9-1bc7476d2ef3
-- title:
--   Ker Conj Mean: pair Std K
-- statement:
--   The Ker Conj Mean construction uses the pair Std K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DictionaryDepthPairStandard.lean#L81-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DictionaryDepthPairStandard.lean#L81-L109

import Mathlib
import Definitions.hex_de.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NrmOneNonneg
import Definitions.hex_23.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteTopOfDictionaryDepth
import Definitions.hex_85.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstMeanLogAreaLogThetaNormLe
import Definitions.hex_2e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbeddingsCurveFieldAboveFiniteNonemptyStatement
import Definitions.hex_56.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalEqualSignKernelsLargeConstantsStatement
import Definitions.hex_7f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateTopBoundOfInputsStatement
import Definitions.hex_a4.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OppositeKernelsRationalRowMapLargeConstantsStatement
import Definitions.hex_6d.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateRowBoundOfDictionaryStatement
import Definitions.hex_c9.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DictionaryDepthPairStandard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.SumSize GlobalTheory.KerConjMean GlobalTheory.SumSize.OppConj
open GlobalTheory GlobalTheory.KerConjMean
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.KerConjMean.pairStdK : GlobalTheory.FunPr.Hypotheses₂ → (∀ D, GlobalTheory.NormSum.Inp D) → DictK → DepthK → PairStdK := by sorry
