-- Prove2me | Theorems.hex_92.hex_c3.Thm_GlobalTheory_HeightCounting_not_mono0_lpSp
-- name    : GlobalTheory.HeightCounting.not_mono0_lpSp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:28:28.379023+00:00
-- url     : https://prove2.me/theorems/92c31068-b782-5e04-82bd-876f76b9b89b
-- title:
--   Height Counting: not mono0 lp Sp
-- statement:
--   The Height Counting construction uses the not mono0 lp Sp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/SpecialNotMono0.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/SpecialNotMono0.lean#L31-L37

import Mathlib
import Definitions.hex_d8.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlocksUnique
import Definitions.hex_b2.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SpecialNotMono0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting
open Formalism.BasicNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.L2.Host GlobalTheory.WeilDeligne

theorem GlobalTheory.HeightCounting.not_mono0_lpSp {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} (h : IsPlaceOver A w) {n : ℕ} (hn : 2 ≤ n) :
    ¬ (WD.lpSp h n).mono0 := by sorry
