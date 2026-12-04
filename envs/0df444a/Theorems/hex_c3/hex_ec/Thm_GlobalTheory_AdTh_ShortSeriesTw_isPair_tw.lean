-- Prove2me | Theorems.hex_c3.hex_ec.Thm_GlobalTheory_AdTh_ShortSeriesTw_isPair_tw
-- name    : GlobalTheory.AdTh.ShortSeriesTw.isPair_tw
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:10:18.808462+00:00
-- url     : https://prove2.me/theorems/c3ece3b4-bc8b-54f8-93c2-0ce78332ac35
-- title:
--   Short Series Tw: is Pair tw
-- statement:
--   The Short Series Tw construction uses the is Pair tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmulEqOfHatCNeZeroOf.lean#L70-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmulEqOfHatCNeZeroOf.lean#L70-L144

import Mathlib
import Definitions.hex_b2.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KerDatTuple
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_26.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelPointSmulIntegralOfFourierCoeffNeZero
import Definitions.hex_a3.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIsometrySignSecond
import Definitions.hex_c5.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairRecordCore
import Definitions.hex_ad.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelOneClassEqClassicalShortSeries
import Definitions.hex_09.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MovedFiniteDatumEqSumRationalRootTranslates
import Definitions.hex_16.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecOfEqSumHeis
import Definitions.hex_16.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulEqOfHatCNeZeroOf
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.ShortSeriesTw
open GlobalTheory.AdTh.MovedDatum GlobalTheory.AdTh.ShortSeries

theorem GlobalTheory.AdTh.ShortSeriesTw.isPair_tw (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T0 : Type)
    (A : Formalism.L2.DIV.FamIn D.what₂.LL G Pl0 T0 D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
    (R : RealDat D A Ks) (F : Face D A) (hC : GlobalTheory.Hk3.Core R F) (i : Fin D.R.m) (hV : VStd D i)
    (χ : (AE D)ˣ →* Circle) (ω : GlobalTheory.OnTies.WeilRep D i) (hω : GlobalTheory.OnCmp.IsWeilTw R i χ ω)
    (ξ : Formalism.L2.Host.HChar D.host.E) (hchr : ChrEq χ ξ) (hfin : ∃ n : ℕ, 0 < n ∧ ξ.OrderDvd n)
    (Q : Finset (Formalism.L2.DIV.Pl D.host.E))
    (hram : ∀ PP, ¬ ξ.UnrAt PP ↔ PP ∈ Q ∨ ∃ PP' ∈ Q, Formalism.IndefR.Lev.IsConjPl PP' PP)
    (e : AE D) (he : IsIdemSum e (R.Pg ∪ Q)) :
    IsPair R.ψ R.θ (Vc D i) (Wc D i) (Lift.chrTh (Lift.tup R.mu0 χ) R.eta ((i : ℕ) + 1)).1
      (Lift.chrTh (Lift.tup R.mu0 χ) R.eta ((i : ℕ) + 1)).2 ω := by sorry
