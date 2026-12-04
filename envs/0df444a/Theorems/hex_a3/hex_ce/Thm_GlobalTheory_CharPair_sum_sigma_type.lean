-- Prove2me | Theorems.hex_a3.hex_ce.Thm_GlobalTheory_CharPair_sum_sigma_type
-- name    : GlobalTheory.CharPair.sum_sigma_type
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:57:39.881484+00:00
-- url     : https://prove2.me/theorems/a3ce3bd2-582c-5b0c-b4db-824bbbeaa832
-- title:
--   Char Pair: sum sigma type
-- statement:
--   The Char Pair construction uses the sum sigma type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CharacterBoundPairsOfPlacesIntegralChart.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CharacterBoundPairsOfPlacesIntegralChart.lean#L18-L24

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_e9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsIntegralGaugedFormalGroupLawPairData
import Definitions.hex_c0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCharactersBoundedMinorEigenspaceStatement
import Definitions.hex_38.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvExpLinearPartIntegralCharMemIntegralGermStatement
import Definitions.hex_97.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CharacterBoundPairsOfPlacesIntegralChart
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
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.CharPair

theorem GlobalTheory.CharPair.sum_sigma_type {M : Type} [AddCommMonoid M] {d : ℕ} [NeZero d] (m : ZMod d → ℕ) (a : ZMod d)
    (f : (Σ b : ZMod d, Fin (m b)) → M) (hf : ∀ x, x.1 ≠ a → f x = 0) : ∑ x, f x = ∑ i : Fin (m a), f ⟨a, i⟩ := by sorry
