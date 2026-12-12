-- Prove2me | Theorems.hex_58.hex_b7.Thm_GlobalTheory_DefForm_coordForm_mem
-- name    : GlobalTheory.DefForm.coordForm_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:55:02.230251+00:00
-- url     : https://prove2.me/theorems/58b7afde-acb1-5d2d-a02b-7ed45be259d5
-- title:
--   Def Form: coord Form mem
-- statement:
--   The Def Form construction uses the coord Form mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPosDefBalancedRealFormCmField.lean#L30-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPosDefBalancedRealFormCmField.lean#L30-L39

import Mathlib
import Definitions.hex_c6.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegelZeroFront
import Definitions.hex_7b.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPosDefBalancedRealFormCmField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RedTh NumberField GlobalTheory.PolFan ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.DefForm
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.DefForm.coordForm_mem [IsCMField E] (H : Host E) (m : ℕ) : coordForm (E := E) m ∈ realForms H.bar (Fin m → 𝓞 E) := by sorry
