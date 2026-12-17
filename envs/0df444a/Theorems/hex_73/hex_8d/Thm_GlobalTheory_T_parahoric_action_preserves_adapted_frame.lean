-- Prove2me | Theorems.hex_73.hex_8d.Thm_GlobalTheory_T_parahoric_action_preserves_adapted_frame
-- name    : GlobalTheory.T.parahoric_action_preserves_adapted_frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:23:11.378612+00:00
-- url     : https://prove2.me/theorems/738d4db2-7bbd-5b92-a432-47fcd76fcd9e
-- title:
--   T: parahoric action preserves adapted frame
-- statement:
--   The T construction uses the parahoric action preserves adapted frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParahoricActionPreservesAdaptedFrameStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParahoricActionPreservesAdaptedFrameStatement.lean#L8-L9

import Mathlib
import Definitions.hex_0d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParahoricActionPreservesAdaptedFrame
import Mathlib
import Definitions.hex_d0.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFramePullbackSections
import Definitions.hex_7f.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParahoricActionPreservesAdaptedFrameStatement
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.FlagBundle GlobalTheory.ProjVar GlobalTheory.FlagCell GlobalTheory.FlagConnect GlobalTheory.CovTest GlobalTheory.FlagOverField
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.parahoric_action_preserves_adapted_frame : ∀ (F : Type) [Field F] (Y : Var F) (ι : Type) [Fintype ι] (r : ι → ℕ) (E : ι → (Sp F).Modules) (e : ∀ a, Fin (r a) → Γ(E a, ⊤)) (fl : ∀ a, Vert.Flag ((Scheme.Modules.pullback Y.str).obj (E a)) (r a)), (∀ a, IsVB (E a) (r a)) → (∀ a, IsFrame (e a)) → ∀ (y : Y.X) (A g : Mat r Y.Fn), AdFrame e fl y A → Par r ((ratOf Y).O y).toSubring g → AdFrame e fl y (g * A) := by sorry
