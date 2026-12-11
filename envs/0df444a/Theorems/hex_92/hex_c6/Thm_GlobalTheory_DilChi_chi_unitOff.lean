-- Prove2me | Theorems.hex_92.hex_c6.Thm_GlobalTheory_DilChi_chi_unitOff
-- name    : GlobalTheory.DilChi.chi_unitOff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T13:33:00.5843+00:00
-- url     : https://prove2.me/theorems/92c61da1-38b1-5642-b530-6458a5a13039
-- title:
--   Dil Chi: chi unit Off
-- statement:
--   The Dil Chi construction uses the chi unit Off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedSplittingCharacterUnitOffPlaces.lean#L79-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedSplittingCharacterUnitOffPlaces.lean#L79-L120

import Mathlib
import Definitions.hex_df.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NabBaseChange
import Definitions.hex_23.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ActsLinOfSplitLin
import Definitions.hex_39.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteRamifiedPlacesHeckeCharacter
import Definitions.hex_ee.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowEqSpan
import Definitions.hex_ad.hex_d7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemFin
import Definitions.hex_06.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterConjHalfIdeleEqProdLocalStatement
import Definitions.hex_5f.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedSplittingCharacterUnitOffPlaces
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_d4.hex_74.Thm_GlobalTheory_IsLogBounded_diagonal
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR
open Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.ConjTwist GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.OnTies GlobalTheory.OnCmp GlobalTheory.BaseCmp
open Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DilChi
open GlobalTheory.ChiUnit

theorem GlobalTheory.DilChi.chi_unitOff : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T0 : Type) (A : FamIn D.what₂.LL G Pl0 T0 D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), GlobalTheory.Hk3.Core R F → QGuard R → ∀ (i : Fin D.R.m), VStd D i → ∀ (ξ : Formalism.L2.Host.HChar D.host.E) (χ : (AE D)ˣ →* Circle) (ξR : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ) (Q : Finset (Pl D.host.E)) (ω : WeilRep D i) (φ : WO (Vc D i) (Wc D i) → ℂ), KerDat R i ξ χ ξR Q ω φ → (∃ t, Q ⊆ R.Q t) → ∀ N : ℕ, N ≠ 0 → (∀ PP ∈ Q, (N : 𝓞 D.host.E) ∈ PP.asIdeal) → ∀ eQ : AE D, IsIdemSum eQ Q → ∀ ϖ : 𝓞 D.host.E, (ϖ : D.host.E) ≠ 0 → (∀ PP ∈ Q, ϖ ∈ PP.asIdeal ∧ ϖ ∉ PP.asIdeal ^ 2) → ∀ z : GA D (Vc D i), mt (Vc D i) z = Matrix.diagonal (fun _ => eQ * incA D ((ϖ : D.host.E)⁻¹) + cA D eQ * cA D (incA D (ϖ : D.host.E)) + (1 - eQ - cA D eQ)) → ∀ x : (AE D)ˣ, IsDetAt (cA D eQ) (Vc D i) z x → UnitOff N ((((Lift.chrTh (Lift.tup R.mu0 χ) R.eta ((i : ℕ) + 1)).2 x : Circle) : ℂ))⁻¹ := by sorry
