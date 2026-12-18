-- Prove2me | Theorems.hex_b8.hex_19.Thm_GlobalTheory_GSep_TransTerms_transExp_of_frExp
-- name    : GlobalTheory.GSep.TransTerms.transExp_of_frExp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T02:46:31.989477+00:00
-- url     : https://prove2.me/theorems/b819bf67-7f78-5308-a36b-b589965b84a4
-- title:
--   Trans Terms: trans Exp of fr Exp
-- statement:
--   The Trans Terms construction uses the trans Exp of fr Exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslationExponentOfFrameExponent.lean#L24-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslationExponentOfFrameExponent.lean#L24-L66

import Mathlib
import Definitions.hex_24.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwistAtEach
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_bf.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumFCompEquiv
import Definitions.hex_3f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkZeta
import Definitions.hex_7a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TxFrameTranslate
import Definitions.hex_30.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrExp
import Definitions.hex_61.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_YKThNeZero
import Definitions.hex_9b.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMemberTermsCoefficientsUniqueStatement
import Definitions.hex_bf.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationExponentOfFrameExponent
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.Poinc.Sep
open GlobalTheory.UT.CoefBasic
open GlobalTheory.GSep GlobalTheory.GSep.TransTerms
open GlobalTheory GlobalTheory.GSep GlobalTheory.GSep.TransTerms

theorem GlobalTheory.GSep.TransTerms.transExp_of_frExp : ∀ (I : Type) (X₁ : GlobalTheory.GSep.GSet) (z₁ : X₁.M.Z) (act : I → (X₁.ρ.P.A ⟶ X₁.ρ.P.A)) (x₀ : X₁.S.Gam), X₁.M.Div X₁.S.th x₀ z₁ → ∀ (V : Type) [CommRing V] [IsDomain V] [IsLocalRing V] (ev : X₁.M.Z.presheaf.stalk z₁ →+* V) (Y : Type) [AddCommGroup Y] (t : Y → V) (δ : I → Y → Y) (𝔪 : GlobalTheory.GSep.GMem X₁ z₁ act V ev Y t δ), ∀ a ∈ X₁.S.HH X₁.M z₁, ∀ τ ∈ X₁.S.TT X₁.M z₁, ∀ e : ℕ, GlobalTheory.GSep.TransTerms.FrExp 𝔪 a τ e → GlobalTheory.GSep.TransTerms.TransExp 𝔪 x₀ a τ e := by sorry
