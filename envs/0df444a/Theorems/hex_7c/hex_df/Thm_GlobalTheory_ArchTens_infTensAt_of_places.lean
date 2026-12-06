-- Prove2me | Theorems.hex_7c.hex_df.Thm_GlobalTheory_ArchTens_infTensAt_of_places
-- name    : GlobalTheory.ArchTens.infTensAt_of_places
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:49:08.538796+00:00
-- url     : https://prove2.me/theorems/7cdfcf8a-0e5e-59eb-9aa7-8cf333e79bf9
-- title:
--   Arch Tens: inf Tens At of places
-- statement:
--   The Arch Tens construction uses the inf Tens At of places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InfiniteTensorBound.lean#L20-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InfiniteTensorBound.lean#L20-L35

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_a2.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceSzNonneg
import Definitions.hex_da.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlipBoundOfHyp
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DataBoundOfHalfFlipStatement
import Definitions.hex_b4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientBoundOfPublishedInputsStatement
import Definitions.hex_08.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteTensorBound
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
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open GlobalTheory GlobalTheory.ArchTens
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.ArchTens.infTensAt_of_places {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
    {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} (ch : Choice R) {C : ℝ} (hC : 0 ≤ C)
    (hd : DatAt ch (C / 2)) (hc : CoefAt ch (C / 2)) : InfTensAt ch C := by sorry
