-- Prove2me | Theorems.hex_c0.hex_dd.Thm_P2M_GlobalTheory_KFinStruct_conj_lie__aa4e5e5e23fd
-- name    : P2M_GlobalTheory_KFinStruct_conj_lie__aa4e5e5e23fd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:59:38.7704+00:00
-- url     : https://prove2.me/theorems/c0dd64cd-9b21-523d-b84a-64cf944a98d7
-- title:
--   P2 M Global Theory KFin Struct conj lie  aa4e5e5e23fd: P2 M Global Theory KFin Struct conj lie  aa4e5e5e23fd
-- statement:
--   The P2 M Global Theory KFin Struct conj lie  aa4e5e5e23fd construction uses the P2 M Global Theory KFin Struct conj lie  aa4e5e5e23fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DiscreteSeriesModelKFinite.lean#L32-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DiscreteSeriesModelKFinite.lean#L32-L40

import Mathlib
import Definitions.hex_c3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RangeSndRel
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_bf.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsAllTiedNotStable
import Definitions.hex_46.hex_53.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesHermitianUniqueOfClassification
import Definitions.hex_1e.hex_b7.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FinitePartTypes
import Definitions.hex_3f.hex_26.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AutomorphicFormUniformLimitDiscreteSeriesSeriesStatement
import Definitions.hex_7a.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_MultLemmas
import Definitions.hex_06.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSumOfMemMultSpan
import Definitions.hex_6a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesModelKFinite
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.FlipRun
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open scoped TensorProduct
open Classical
open GlobalTheory GlobalTheory.KFinStruct
open Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.KFinVec
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem P2M_GlobalTheory_KFinStruct_conj_lie__aa4e5e5e23fd {A B G G' Y : Matrix (Fin n) (Fin n) ℂ} (hAB : A * B = 1) (hG : Aᴴ * G * A = G')
    (hY : Yᴴ * G + G * Y = 0) : (B * Y * A)ᴴ * G' + G' * (B * Y * A) = 0 := by sorry

alias «GlobalTheory».«KFinStruct».«conj_lie'» := P2M_GlobalTheory_KFinStruct_conj_lie__aa4e5e5e23fd
