-- Prove2me | Theorems.hex_80.hex_bb.Thm_Formalism_MainNotions_InnerProductFormulaField_term_of_unf
-- name    : Formalism.MainNotions.InnerProductFormulaField.term_of_unf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:04:04.765274+00:00
-- url     : https://prove2.me/theorems/80bb382c-eb19-57c4-9902-c0bd7522d4ba
-- title:
--   Inner Product Formula Field: term of unf
-- statement:
--   The Inner Product Formula Field construction uses the term of unf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/InnerProductFormulaField.lean#L390-L397
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/InnerProductFormulaField.lean#L390-L397

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InnerProductFormulaField
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Finset MeasureTheory
open Formalism.MainNotions.ZetaProductPairs (qE zetaProd idxPar Lpair)
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (Z : DivX D) (T : ThetaX D) (A : TH.ProvA) (X : Loc D)
variable {D} {T}
attribute [instance] LocC.acVc LocC.moVc LocC.acVD LocC.moVD

theorem Formalism.MainNotions.InnerProductFormulaField.term_of_unf {Y : Formalism.MainNotions.ZetaProductPairs.Loc D T} (h8 : NonzeroBesselPeriodChain D T) (hP : ParametersPolynomiallyBounded T) (hU : UnfoldingAnyLevel Y) (u : D.what₂.Word) :
    ∃ (Xp Yp : ℂ) (d0 : Y.ArchDat u), Xp ≠ 0 ∧ Y.ellT u d0 ≠ 0 ∧ ∀ da, Y.ellT u da * Xp = Y.Au u da * Yp := by sorry
