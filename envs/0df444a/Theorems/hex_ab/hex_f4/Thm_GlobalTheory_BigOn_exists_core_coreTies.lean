-- Prove2me | Theorems.hex_ab.hex_f4.Thm_GlobalTheory_BigOn_exists_core_coreTies
-- name    : GlobalTheory.BigOn.exists_core_coreTies
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:54:15.509391+00:00
-- url     : https://prove2.me/theorems/abf4a4fa-c5b2-5072-8f4f-84086e2373c5
-- title:
--   Big On: exists core core Ties
-- statement:
--   The Big On construction uses the exists core core Ties property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoreTiesOfHyp.lean#L85-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoreTiesOfHyp.lean#L85-L100

import Mathlib
import Definitions.hex_36.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDeltaDelAtOwnAt
import Definitions.hex_01.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCoreJOfChiOKNoVol
import Definitions.hex_86.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotIsUnitNatCastPrimeRingOfIntegers
import Definitions.hex_41.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTwistPlacesAboveK
import Definitions.hex_18.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRichRecordOverChoices
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoreTiesOfHyp
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT
open GlobalTheory.FinalJoin GlobalTheory.FinalJoin2 GlobalTheory.RealIndexBound GlobalTheory.BigOn.Inhab
open GlobalTheory GlobalTheory.BigOn
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}

theorem GlobalTheory.BigOn.exists_core_coreTies (D : D7) (L : SizeData₂ D) (EX : ErrX D) (C : Formalism.L2.Host.CharFrame D)
    (h₁ : FieldOK0 D D.host.pde) (h₂ : FieldOK0 D D.host.pde') (hs : FieldSmall D L)
    (hE : ∀ k, barE D (EX.piG k) ∈ (C.P.pb k).asIdeal.map (algebraMap (𝓞 D.host.K) (𝓞 D.host.E)))
    (hd : ∀ x, ((C.del.1 x : ℂˣ) : ℂ) ∈ FO D) (hd' : ∀ x, ((C.del'.1 x : ℂˣ) : ℂ) ∈ FO D)
    (chi₀ : ℕ → (Formalism.L2.Theta.AE D)ˣ →* Circle) (hchi : ChiOK D chi₀) :
    ∃ J : CoreJ D, LawsJ J ∧ LawsCore J.toCore ∧ J.Q.Canon ∧ (∀ j, 1 ≤ (J.Q.Dw j).p + (J.Q.Dw j).q) ∧ HalfEX J.toCore EX ∧
      J.pb = C.P.pb ∧ (∀ j, J.chiW j J.σ₀ = chi₀ j) ∧ (∃ a : Algebra J.Q.c.F D.what₂.LL, @AlgTie D J a) ∧ IsParametersCompatibleWithCharFrame L EX J C := by sorry
