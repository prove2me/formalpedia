-- Prove2me | Theorems.hex_7b.hex_70.Thm_GlobalTheory_Mum_exists_secB_generating
-- name    : GlobalTheory.Mum.exists_secB_generating
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:44:43.05313+00:00
-- url     : https://prove2.me/theorems/7b706925-d33b-5aed-8709-91457f061b61
-- title:
--   Mum: exists sec B generating
-- statement:
--   The Mum construction uses the exists sec B generating property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSecBGenerating.lean#L14-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSecBGenerating.lean#L14-L28

import Mathlib
import Definitions.hex_59.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsAmpleTensorAmplePowProjective
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_df.hex_67.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegExp
import Definitions.hex_44.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSecBGenerating
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CechPic
open GlobalTheory GlobalTheory.Mum

theorem GlobalTheory.Mum.exists_secB_generating : ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] (D : DegPre R) (α : D.X),
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ (n : ℕ) (b : Fin n → D.SecB k α), ⨆ j, nonzeroLocus (b j) = ⊤ := by sorry
