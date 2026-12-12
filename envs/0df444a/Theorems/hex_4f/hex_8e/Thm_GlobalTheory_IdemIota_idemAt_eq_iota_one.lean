-- Prove2me | Theorems.hex_4f.hex_8e.Thm_GlobalTheory_IdemIota_idemAt_eq_iota_one
-- name    : GlobalTheory.IdemIota.idemAt_eq_iota_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T16:13:21.577071+00:00
-- url     : https://prove2.me/theorems/4f8eb17a-d1e2-5136-9a93-6f5677d29d4a
-- title:
--   Idem Iota: idem At eq iota one
-- statement:
--   The Idem Iota construction uses the idem At eq iota one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SplitPlaceIdempotentEqCompletionEmbeddingOne.lean#L77-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SplitPlaceIdempotentEqCompletionEmbeddingOne.lean#L77-L138

import Mathlib
import Definitions.hex_52.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemUniq
import Definitions.hex_91.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSelfDualLatticeIffIntegralFrameMatricesHalf
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_86.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelAdaptedCharAbs
import Definitions.hex_26.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsIotaAt
import Definitions.hex_f8.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsComplMapEq
import Definitions.hex_4f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFlipDet
import Definitions.hex_76.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlipIdxNeZero
import Definitions.hex_02.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdemSumMulOfSubset
import Definitions.hex_0e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ApplyAddInfRat
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_4b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeZeroOfIsVacO
import Definitions.hex_0c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompAtMtOfMemGfC
import Definitions.hex_31.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PlaceModelIndicatorEqMean
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_c4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartConjMem
import Definitions.hex_74.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceIdempotentEqCompletionEmbeddingOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.SingleDatum GlobalTheory.CoverRead
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory.LevelSeries
noncomputable section
open GlobalTheory GlobalTheory.IdemIota

theorem GlobalTheory.IdemIota.idemAt_eq_iota_one : ∀ (D : D7) (P : Formalism.L2.DIV.Pl D.host.E) (e : AE D), Formalism.L2.NTheta.IsIdemAt e P →
    ∀ ι : P.adicCompletion D.host.E →+ AE D,
      GlobalTheory.DivPtLocal.IsIotaAt (rfl : P.under (𝓞 D.host.F) = P.under (𝓞 D.host.F)) ι → e = ι 1 := by sorry
