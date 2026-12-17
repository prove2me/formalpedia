-- Prove2me | Theorems.hex_d3.hex_db.Thm_GlobalTheory_T_grassmann_cell_span_preserved
-- name    : GlobalTheory.T.grassmann_cell_span_preserved
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:33:30.279557+00:00
-- url     : https://prove2.me/theorems/d3db40b6-1508-5f50-999e-451d9b3550f3
-- title:
--   T: grassmann cell span preserved
-- statement:
--   The T construction uses the grassmann cell span preserved property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GrassmannCellSpanPreservedStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GrassmannCellSpanPreservedStatement.lean#L11-L12

import Mathlib
import Definitions.hex_93.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrassmannCellSpanPreserved
import Definitions.hex_44.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompGvec
import Definitions.hex_41.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrassmannCellSpanPreservedStatement
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.LocM GlobalTheory.LieMet GlobalTheory.DRFlag GlobalTheory.GrCl
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.FlagMod (ev tanPull initSpan)
open GlobalTheory.FlagEmb (plN plk lform LeftInv)
open GlobalTheory.ProjSpace (pt)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.grassmann_cell_span_preserved : ∀ (S : Type) [CommRing S] (m a k b : ℕ) (Q : Type) [AddCommGroup Q] [Module S Q] (c : Fin m → Q) (w : GPm m a b) (x : GVar m a k b → S), a ≤ k → k ≤ b → (LinearIndependent S c → LinearIndependent S (gvec c w x)) ∧ Submodule.span S (Set.range (gvec c w x)) = Submodule.span S (Set.range c) ∧ ∀ e : ℕ, e ≤ a ∨ b ≤ e → initSpan S (gvec c w x) e = initSpan S c e := by sorry
