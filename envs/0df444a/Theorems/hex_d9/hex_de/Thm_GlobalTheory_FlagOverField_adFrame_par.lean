-- Prove2me | Theorems.hex_d9.hex_de.Thm_GlobalTheory_FlagOverField_adFrame_par
-- name    : GlobalTheory.FlagOverField.adFrame_par
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:00:43.268632+00:00
-- url     : https://prove2.me/theorems/d9de9a19-6f80-5a45-ab2e-253476e1b0b8
-- title:
--   Flag Over Field: ad Frame par
-- statement:
--   The Flag Over Field construction uses the ad Frame par property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedFrameParahoricTransition.lean#L28-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedFrameParahoricTransition.lean#L28-L61

import Mathlib
import Definitions.hex_d0.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFramePullbackSections
import Definitions.hex_2b.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFrameParahoricTransition
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.FlagBundle GlobalTheory.ProjVar GlobalTheory.FlagCell GlobalTheory.CovTest GlobalTheory.FlagOverField
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagOverField
open GlobalTheory.Cartier
variable {F : Type} [Field F] {Y : Var F}

theorem GlobalTheory.FlagOverField.adFrame_par : ∀ (F : Type) [Field F] (Y : Var F) (ι : Type) [Fintype ι] (r : ι → ℕ) (E : ι → (Sp F).Modules) (e : ∀ a, Fin (r a) → Γ(E a, ⊤)) (fl : ∀ a, Vert.Flag ((Scheme.Modules.pullback Y.str).obj (E a)) (r a)), (∀ a, IsVB (E a) (r a)) → (∀ a, IsFrame (e a)) → ∀ (y : Y.X) (A : Mat r Y.Fn), AdFrame e fl y A → Par 0 ((ratOf Y).O y).toSubring A ∧ ∀ A' : Mat r Y.Fn, AdFrame e fl y A' → Par r ((ratOf Y).O y).toSubring (A' * A⁻¹) := by sorry
