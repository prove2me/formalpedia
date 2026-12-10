-- Prove2me | Theorems.hex_53.hex_15.Thm_GlobalTheory_PDForm_Nbhd_agree
-- name    : GlobalTheory.PDForm.Nbhd.agree
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T08:20:02.444462+00:00
-- url     : https://prove2.me/theorems/5315a95c-b1c2-5972-9ada-d5d530039d43
-- title:
--   Nbhd: agree
-- statement:
--   The Nbhd construction uses the agree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneFormQuotientClassEqOfRelDifferences.lean#L231-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneFormQuotientClassEqOfRelDifferences.lean#L231-L246

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_82.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniqueIsConnOfLift_a61e269281e73a94
import Definitions.hex_4b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormQuotientClassEqOfRelDifferences
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c1.hex_cc.Thm_GlobalTheory_ArcDataDescent_agree
import Theorems.hex_d8.hex_a7.Thm_GlobalTheory_SS_ArcInf_TwoVar_rel
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_2a.hex_3e.Thm_GlobalTheory_ZH_TorsionSection_agree
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1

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
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers TrivSqZeroExt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm
open GlobalTheory.CrysConn
open GlobalTheory GlobalTheory.PDForm GlobalTheory.PDForm.Nbhd
variable {R B C : Type} [CommRing R] [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]
  {J : Ideal B} {δ : DividedPowers J}

theorem GlobalTheory.PDForm.Nbhd.agree (hr : ∀ x ∈ rel R δ, ∀ y, x * y ∈ rel R δ) (f g : DR R C → DR R B)
    (fa : ∀ x y, f (x + y) - f x - f y ∈ rel R δ) (fm : ∀ x y, f (x * y) - f x * f y ∈ rel R δ)
    (ga : ∀ x y, g (x + y) - g x - g y ∈ rel R δ) (gm : ∀ x y, g (x * y) - g x * g y ∈ rel R δ)
    (h0 : ∀ c, f (algebraMap C _ c) - g (algebraMap C _ c) ∈ rel R δ)
    (h1 : ∀ c, f (ι1 (D R C c)) - g (ι1 (D R C c)) ∈ rel R δ) (x : DR R C) : f x - g x ∈ rel R δ := by sorry
