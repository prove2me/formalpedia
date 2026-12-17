-- Prove2me | Theorems.hex_66.hex_b5.Thm_GlobalTheory_FlagOverField_adFrame_par_mul
-- name    : GlobalTheory.FlagOverField.adFrame_par_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:59:57.455486+00:00
-- url     : https://prove2.me/theorems/66b50460-5d80-58c5-afbf-836be4a2b7d1
-- title:
--   Flag Over Field: ad Frame par mul
-- statement:
--   The Flag Over Field construction uses the ad Frame par mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParahoricActionPreservesAdaptedFrame.lean#L22-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParahoricActionPreservesAdaptedFrame.lean#L22-L54

import Mathlib
import Definitions.hex_d0.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFramePullbackSections
import Definitions.hex_0d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParahoricActionPreservesAdaptedFrame
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.FlagBundle GlobalTheory.ProjVar GlobalTheory.FlagCell GlobalTheory.FlagConnect GlobalTheory.CovTest GlobalTheory.FlagOverField
open scoped Classical
open GlobalTheory GlobalTheory.FlagOverField
open GlobalTheory.Cartier

theorem GlobalTheory.FlagOverField.adFrame_par_mul (F : Type) [Field F] (Y : Var F) (ι : Type) [Fintype ι] (r : ι → ℕ) (E : ι → (Sp F).Modules)
    (e : ∀ a, Fin (r a) → Γ(E a, ⊤))
    (fl : ∀ a, Vert.Flag ((Scheme.Modules.pullback Y.str).obj (E a)) (r a))
    (_ : ∀ a, IsVB (E a) (r a)) (_ : ∀ a, IsFrame (e a)) (y : Y.X) (A g : Mat r Y.Fn)
    (hA : AdFrame e fl y A) (hg : Par r ((ratOf Y).O y).toSubring g) : AdFrame e fl y (g * A) := by sorry
