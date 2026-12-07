-- Prove2me | Theorems.hex_d8.hex_97.Thm_GlobalTheory_KerConjMean_pairStdAt_of
-- name    : GlobalTheory.KerConjMean.pairStdAt_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:10:57.312131+00:00
-- url     : https://prove2.me/theorems/d897e977-0919-5114-819f-2930329d63d4
-- title:
--   Ker Conj Mean: pair Std At of
-- statement:
--   The Ker Conj Mean construction uses the pair Std At of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DictionaryDepthPairStandard.lean#L43-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DictionaryDepthPairStandard.lean#L43-L77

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
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_2d.hex_f1.Thm_PI_BiaddZpLinW_t0
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext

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
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} (ch : Choice R)

theorem GlobalTheory.KerConjMean.pairStdAt_of (C b C1 : ℝ)
    (hmA : Formalism.PairingDivisionLocalBalance.meanInf D.what₂.LL (fun p => avg D ch.S.Z.δ ch.S.Z.t0 p.embedding (hArea D ch.S.Z.δ ch.S.Z.t0)) ≤
      C1 * Real.log b)
    (hmT : Formalism.PairingDivisionLocalBalance.meanInf D.what₂.LL (fun p => avg D ch.S.Z.δ ch.S.Z.t0 p.embedding (hTh D ch.S.Z.δ ch.S.Z.t0)) ≤
      C1 * Real.log b)
    (hfin : ∀ σ : D.what₂.LL →+* ℂ, (ext D ch.S.Z.δ ch.S.Z.t0 σ).Finite ∧ (ext D ch.S.Z.δ ch.S.Z.t0 σ).Nonempty)
    (hRT : RatTopAt ch) (hCT : ConjTopAt ch (C / 2) b C1) (hRR : RatRowAt ch) (hCR : ConjRowAt ch (C / 2) b C1) :
    PairStdAt ch C b := by sorry
