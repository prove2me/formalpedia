-- Prove2me | Theorems.hex_99.hex_ad.Thm_UpperTheory_WildA_lossOne
-- name    : UpperTheory.WildA.lossOne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T01:06:00.951329+00:00
-- url     : https://prove2.me/theorems/99ad13dd-6514-5186-97ce-fd02b754958f
-- title:
--   Wild A: loss One
-- statement:
--   The Wild A construction uses the loss One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/WildJets/LossOne.lean#L72-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/WildJets/LossOne.lean#L72-L131

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_aa.hex_37.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ExistsSmallSpherical
import Definitions.hex_cb.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicValuationThetaKernelJetBound
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Definitions.hex_96.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VwNatCastNonneg
import Definitions.hex_53.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JetKapIff
import Definitions.hex_41.hex_51.Def_Development_AutomorphicArithmetic_CyclotomicBounds_WildJets_KerLe
import Definitions.hex_a6.hex_4e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_WildJets_DepSum
import Definitions.hex_56.hex_a2.Def_Development_AutomorphicArithmetic_CyclotomicBounds_WildJets_LogSum
import Definitions.hex_7d.hex_be.Def_Development_AutomorphicArithmetic_CyclotomicBounds_WildJets_LossOne
import Theorems.hex_c4.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_small

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem UpperTheory.WildA.lossOne :
    ∀ C1 : ℝ, 0 < C1 → ∃ C0 : ℝ, 0 < C0 ∧ ∀ {D : D7} {T : Type} {L : LevCh D T} {sc : GlobalTheory.ChiGrid.Consts} {G : GlobalTheory.ChiGrid.GridData L sc} (large₂ : SizeData₂ D), GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup.SizeRows large₂ → HostHyp D → sc.cGap = 1 →
      ∀ (S : Finset ℕ) (δ : ℕ → ℝ), GlobalTheory.NormSum.Letters D S δ → ∃ (S' : Finset ℕ) (h : ℕ → ℝ),
        GlobalTheory.NormSum.Exponents S' h (C0 * D.R.f * (bigN D : ℝ) ^ 2 * (Real.log large₂.sc.b + sig G) * large₂.sc.b) ∧
        ∀ p : GlobalTheory.ChiGrid.Pair T, DefPair D.R.m p → ∀ l : ℕ, l.Prime →
          C1 * GlobalTheory.SumSize.TopInt.kerLoss G δ C1 large₂.sc.b p.small p.big l (depL G l) ≤ h l := by sorry
