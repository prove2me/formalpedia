-- Prove2me | Theorems.hex_ae.hex_7b.Thm_GlobalTheory_LevelPrimePower_exists_normal
-- name    : GlobalTheory.LevelPrimePower.exists_normal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:46:38.997002+00:00
-- url     : https://prove2.me/theorems/ae7b4cb8-f01c-5ea1-a7ce-963588b6bd43
-- title:
--   Level Prime Power: exists normal
-- statement:
--   The Level Prime Power construction uses the exists normal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimePowerGaloisExtSymplecticLevel.lean#L51-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimePowerGaloisExtSymplecticLevel.lean#L51-L68

import Mathlib
import Definitions.hex_2d.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LamRange
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_d9.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalEndOfEighthPowerOfPolAVPullback
import Definitions.hex_27.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleSymmetryHypothesisOfPolAVPullback
import Definitions.hex_d0.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalisationModelFiniteExtension
import Definitions.hex_6b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArithBaseFiniteContainingRootOfUnity
import Definitions.hex_16.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_E8ThetaSetupGenericPointExists
import Definitions.hex_55.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SharpPolarizationPullbackStable
import Definitions.hex_cd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFractionRingOfForallDiv
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaSystemOfPolarisedLevel
import Definitions.hex_42.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticLevelGenericFibreGaloisExtension
import Definitions.hex_ae.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimePowerGaloisExtSymplecticLevel
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_07.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantNormalForms_exists_normal
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1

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
noncomputable section
open GlobalTheory GlobalTheory.LevelPrimePower

theorem GlobalTheory.LevelPrimePower.exists_normal {G A : Type} [Group G] [CommGroup A] (ρ : G → A →* A) (h1 : ∀ x, ρ 1 x = x)
    (hm : ∀ σ τ x, ρ (σ * τ) x = ρ σ (ρ τ x)) (ℓ e : ℕ) (hf : ∀ σ x, x ^ ℓ = 1 → ρ σ x = x) :
    ∃ H : Subgroup G, H.Normal ∧ (∀ σ, σ ^ ℓ ^ e ∈ H) ∧ ∀ σ ∈ H, ∀ x, x ^ ℓ ^ e = 1 → ρ σ x = x := by sorry
