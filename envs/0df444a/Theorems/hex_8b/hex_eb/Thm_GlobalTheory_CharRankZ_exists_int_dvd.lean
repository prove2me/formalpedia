-- Prove2me | Theorems.hex_8b.hex_eb.Thm_GlobalTheory_CharRankZ_exists_int_dvd
-- name    : GlobalTheory.CharRankZ.exists_int_dvd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-11T06:02:31.745986+00:00
-- url     : https://prove2.me/theorems/8beb6525-d218-52ad-a45c-e9da2ef7cef7
-- title:
--   Char Rank Z: exists int dvd
-- statement:
--   The Char Rank Z construction uses the exists int dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TorsionRankBound.lean#L66-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TorsionRankBound.lean#L66-L72

import Mathlib
import Definitions.hex_7c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasLinForms
import Definitions.hex_f8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormallyUnramifiedEtaleCompletion
import Definitions.hex_68.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionRankBound
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
noncomputable section
open GlobalTheory GlobalTheory.CharRankZ

theorem GlobalTheory.CharRankZ.exists_int_dvd {E : Type} [Field E] [NumberField E] (a : 𝓞 E) (ha : a ≠ 0) :
    ∃ (c : ℤ) (b : 𝓞 E), c ≠ 0 ∧ (c : 𝓞 E) = a * b := by sorry
