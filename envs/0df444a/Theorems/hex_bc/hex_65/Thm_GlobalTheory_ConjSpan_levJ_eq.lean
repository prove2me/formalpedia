-- Prove2me | Theorems.hex_bc.hex_65.Thm_GlobalTheory_ConjSpan_levJ_eq
-- name    : GlobalTheory.ConjSpan.levJ_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:35:10.697111+00:00
-- url     : https://prove2.me/theorems/bc65563c-9c24-5788-ba0b-80a75b59fd45
-- title:
--   Conj Span: lev J eq
-- statement:
--   The Conj Span construction uses the lev J eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemGfCOfSuppAtIdem.lean#L110-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemGfCOfSuppAtIdem.lean#L110-L113

import Mathlib
import Definitions.hex_0d.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoefScale
import Definitions.hex_cb.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspFormLinearRelationDefinedOverCoreField
import Definitions.hex_68.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharPowPrimeOrderEmbeddingsDifferByCoprimePower
import Definitions.hex_5f.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConjTupRefl
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_8c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesVecFlatEqSum
import Definitions.hex_4d.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoversRep
import Definitions.hex_8f.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemGfCOfSuppAtIdem
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_28.hex_5a.Thm_GlobalTheory_ConjGen_levJ_eq
import Theorems.hex_ff.hex_a2.Thm_GlobalTheory_PinsNormal_levJ_eq
import Theorems.hex_32.hex_fc.Thm_GlobalTheory_RepsCompare_levJ_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ExportSeries GlobalTheory.ConjTwist
noncomputable section
open GlobalTheory GlobalTheory.ConjSpan

theorem GlobalTheory.ConjSpan.levJ_eq {D : D7} {S T : HSp D} (B : Base S T) (ψ ψ' : Twist D Circle) (h : ψ'.Q = ψ.Q) : B.levJ ψ' = B.levJ ψ := by sorry
