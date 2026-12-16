-- Prove2me | Theorems.hex_5f.hex_f8.Thm_GlobalTheory_T_rationalPart_denominator_bounded_by_prime_power
-- name    : GlobalTheory.T.rationalPart_denominator_bounded_by_prime_power
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:22:01.107796+00:00
-- url     : https://prove2.me/theorems/5ff8b6d0-8e89-53e5-b185-0e30921d9f65
-- title:
--   T: rational Part denominator bounded by prime power
-- statement:
--   The T construction uses the rational Part denominator bounded by prime power property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RationalPartDenominatorBoundedByPrimePowerStatement.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RationalPartDenominatorBoundedByPrimePowerStatement.lean#L21-L22

import Mathlib
import Definitions.hex_86.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalPartDenominatorBoundedByPrimePower
import Mathlib
import Definitions.hex_2a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValRingLocRing
import Definitions.hex_e1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TendstoSmulZeroOfCompact
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_73.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatAtTrivAtOfSplit
import Definitions.hex_d5.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdentityClassLatticeEqSelfDualFrameLattice
import Definitions.hex_29.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalPartDenominatorBoundedByPrimePowerStatement
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rationalPart_denominator_bounded_by_prime_power : ∀ (D : D7) (V : HSp D), Bridge.hLat V 1 = Formalism.L2.Pj.stdLat D.host.E V.rank → ∀ l : ℕ, l.Prime → ∀ s : GA D V, ∃ c : ℕ, ∀ z : GA D V, OneAt V l z → ∀ (γ h : GA D V) (γ' : GL (Fin V.rank) D.host.E) (k : Bridge.Gf V) (bad : ℕ), GlobalTheory.Member.IsRat V γ γ' → l ∣ bad → SplitOffBad V bad h → Bridge.hLat V k = Formalism.L2.Pj.stdLat D.host.E V.rank → Bridge.hLat V k⁻¹ = Formalism.L2.Pj.stdLat D.host.E V.rank → fin V (s * z) = fin V γ * fin V h * k → DenomAt l c γ' := by sorry
