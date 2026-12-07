-- Prove2me | Theorems.hex_7f.hex_6f.Thm_GlobalTheory_StdAtPrime_latAt_trivAt_of_split
-- name    : GlobalTheory.StdAtPrime.latAt_trivAt_of_split
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:40:54.497112+00:00
-- url     : https://prove2.me/theorems/7f6f0a30-d87f-51f1-83f4-bf277bcb5184
-- title:
--   Std At Prime: lat At triv At of split
-- statement:
--   The Std At Prime construction uses the lat At triv At of split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LatAtTrivAtOfSplit.lean#L68-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LatAtTrivAtOfSplit.lean#L68-L139

import Mathlib
import Definitions.hex_76.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsInertTop
import Definitions.hex_8d.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemLatAtIffHat
import Definitions.hex_c5.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesThird
import Definitions.hex_6e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfFiniteIndex
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_3d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameTwistFamilySpecializationGood
import Definitions.hex_43.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumPowersUnramifiedEtaTilde
import Definitions.hex_c1.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceIdempotentComponentsConjValuationStatement
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePlaceIdempotentBaseChangeAdeles
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_d5.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdentityClassLatticeEqSelfDualFrameLattice
import Definitions.hex_14.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BndMul
import Definitions.hex_58.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsBoundedPrimeToDenomGLAndInvOfEqOneOffFiniteStatement
import Definitions.hex_ee.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BoundedEntriesIntegralStatement
import Definitions.hex_7e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupportedAdelicPointEqOneWhereIdempotentVanishesStatement
import Definitions.hex_dc.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdempotentAddConjSupportFinitePrimeToPStatement
import Definitions.hex_73.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatAtTrivAtOfSplit
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem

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
open GlobalTheory.ExportSeries (Base Twist Weight PairRep GLR detChar detFam fockGL harm harmLat IsCoefRing finPt series idem)
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SingleDatum
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.StdAtPrime
set_option maxHeartbeats 1600000

theorem GlobalTheory.StdAtPrime.latAt_trivAt_of_split : ∀ (D : D7) (V W : HSp D) (B : Base V W), B.Good → StdBase B → ∀ (p bad : ℕ), p.Prime → p ∣ bad → ∀ (Q : Finset (Formalism.L2.DIV.Pl D.host.E)), GlobalTheory.ExportSeries.SplitSet Q → (∀ PP ∈ Q, (p : 𝓞 D.host.E) ∉ PP.asIdeal) → ∀ hQ : GA D V, SuppAt (idem Q) V hQ → hQ ∈ GfC V ∧ ∀ (h h' : GA D V) (γ : GQ V) (k : Bridge.Gf V), SplitOffBad V bad h' → Formalism.UG.bc (Lev.swapAE D) k.1 ∈ Formalism.L2.DIV.St B.F.βS → finPt V (h * hQ) = Bridge.ratF V γ * finPt V h' * k → (⟨B.latAt (Bridge.ratF V γ⁻¹ * finPt V h * 1)⟩ : GenLat D.host.E V.rank).TrivAt p := by sorry
