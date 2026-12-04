-- Prove2me | Theorems.hex_90.hex_61.Thm_GlobalTheory_AdTh_ShortSeriesTw_smul_eq_of_hatC_ne_zero_of
-- name    : GlobalTheory.AdTh.ShortSeriesTw.smul_eq_of_hatC_ne_zero_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:09:35.801977+00:00
-- url     : https://prove2.me/theorems/9061b68f-00ae-54a2-a190-00b142b23674
-- title:
--   Short Series Tw: smul eq of hat C ne zero of
-- statement:
--   The Short Series Tw construction uses the smul eq of hat C ne zero of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmulEqOfHatCNeZeroOf.lean#L23-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmulEqOfHatCNeZeroOf.lean#L23-L68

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
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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

theorem GlobalTheory.AdTh.ShortSeriesTw.smul_eq_of_hatC_ne_zero_of (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T0 : Type)
    (A : Formalism.L2.DIV.FamIn D.what₂.LL G Pl0 T0 D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
    (R : RealDat D A Ks) (i : Fin D.R.m) (H : Geo.Tor.Host D.host.E) (Dw : Datum H)
    (ι : Dw.La →ₗ[𝓞 D.host.E] (Fin (Wc D i).rank → D.host.E)) (Q : Finset (Formalism.L2.DIV.Pl D.host.E))
    (Ω : GlobalTheory.OnCmp.DatFn D i) (hΩ : GlobalTheory.OnCmp.ReadsOnly (R.Pg ∪ Q) Ω) (l₂ : Geo.Tor.Level H)
    (φ : (Fin (Vc D i).rank → LevQc Dw l₂) → ℂ) (hφ : GlobalTheory.OnCmp.PhiOf R i Q Ω ι (Mfr l₂ • ⊤) φ)
    (q : Fin (Vc D i).rank → LevQ Dw l₂) (hq : hatC l₂ φ q ≠ 0) (s : 𝓞 D.host.E)
    (hs : ∀ PP ∈ R.Pg ∪ Q, s ∈ PP.asIdeal) (b : Fin (Vc D i).rank) :
    ∃ z : Dw.La, s • (cSep l₂ • levRep (q b)) = l₂.M • z := by sorry
