-- Prove2me | Theorems.hex_5e.hex_90.Thm_GlobalTheory_CompanionTheory_NefKleiman_interNum_top_pos_of_isAmpleLB
-- name    : GlobalTheory.CompanionTheory.NefKleiman.interNum_top_pos_of_isAmpleLB
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:56:22.823488+00:00
-- url     : https://prove2.me/theorems/5e90200c-a341-5dc3-9a8c-066128bfd355
-- title:
--   Nef Kleiman: inter Num top pos of is Ample LB
-- statement:
--   The Nef Kleiman construction uses the inter Num top pos of is Ample LB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/NefEffectiveCones/EventuallyEvalNegOfCoeffNeg.lean#L32-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/NefEffectiveCones/EventuallyEvalNegOfCoeffNeg.lean#L32-L69

import Mathlib
import Definitions.hex_04.hex_72.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_NefEffectiveCones_NefPsEffUpTo
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_dd.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallySubsingletonCohAmplePsEff
import Definitions.hex_cd.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowLeGlobalSectionsDimLineBundlePow
import Definitions.hex_e5.hex_c0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_NefEffectiveCones_EventuallyEvalNegOfCoeffNeg
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Twist
open GlobalTheory.CompanionTheory.NefKleiman
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NefKleiman

theorem GlobalTheory.CompanionTheory.NefKleiman.interNum_top_pos_of_isAmpleLB : ∀ (k : Type) [Field k] (X : Scheme.{0}) [IsIntegral X]
    [Algebra k Γ(X, ⊤)] (hp : IsProjOver (strHom k X)) (n : ℕ)
    (hd : topologicalKrullDim X = (n : WithBot ℕ∞)) (A : LB X) (hA : IsAmpleLB A),
    0 < interNum k (GlobalTheory.structureModule X) (fun _ : Fin n => A) := by sorry
