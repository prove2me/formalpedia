-- Prove2me | Theorems.hex_ca.hex_0e.Thm_GlobalTheory_T_exists_root_divisors_of_frame_bundle
-- name    : GlobalTheory.T.exists_root_divisors_of_frame_bundle
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:03:23.16235+00:00
-- url     : https://prove2.me/theorems/ca0e0efb-7528-56ee-bbe1-5cf6e8ad7b92
-- title:
--   T: exists root divisors of frame bundle
-- statement:
--   The T construction uses the exists root divisors of frame bundle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRootDivisorsOfFrameBundleStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRootDivisorsOfFrameBundleStatement.lean#L8-L9

import Mathlib
import Definitions.hex_5e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRootDivisorsOfFrameBundle
import Mathlib
import Definitions.hex_d0.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFramePullbackSections
import Definitions.hex_0f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRootDivisorsOfFrameBundleStatement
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

theorem GlobalTheory.T.exists_root_divisors_of_frame_bundle : ∀ (F : Type) [Field F] (Y : Var F) (ι : Type) [Fintype ι] (r : ι → ℕ) (E : ι → (Sp F).Modules) (e : ∀ a, Fin (r a) → Γ(E a, ⊤)) (fl : ∀ a, Vert.Flag ((Scheme.Modules.pullback Y.str).obj (E a)) (r a)), (∀ a, IsVB (E a) (r a)) → (∀ a, IsFrame (e a)) → ∀ E' : Fr (ratOf Y) r r, (∀ y A', A' ∈ E'.S y ↔ AdFrame e fl y A') → ∃ gr : GlobalTheory.GoodMetric.Root r → Y.Dv, (∀ x, GlobalTheory.Cartier.toPic (gr x) = GlobalTheory.CechPic.cls ((fl x.1).root x.2) ((fl x.1).isLB_root x.2)) ∧ GlobalTheory.GoodMetric.IsGraded E' gr := by sorry
