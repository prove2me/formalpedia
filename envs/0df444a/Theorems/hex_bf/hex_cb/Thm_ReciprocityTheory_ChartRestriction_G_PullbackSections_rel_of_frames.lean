-- Prove2me | Theorems.hex_bf.hex_cb.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_rel_of_frames
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.rel_of_frames
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:00:19.518674+00:00
-- url     : https://prove2.me/theorems/bfcb3e98-fa94-5b3d-b9b8-e94ed7aa8853
-- title:
--   Pullback Sections: rel of frames
-- statement:
--   The Pullback Sections construction uses the rel of frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/JInjRdOf.lean#L23-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/JInjRdOf.lean#L23-L40

import Definitions.hex_a9.hex_ff.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SpanSteps
import Definitions.hex_c0.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_IndepPts
import Definitions.hex_e0.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadProofs
import Definitions.hex_9f.hex_1a.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameProofs
import Definitions.hex_29.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_JInjRdOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.rel_of_frames {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ} (U : Unf Xo c σ r)
    {a : (E →+* ℂ) × ℕ → ℕ} {n : ℕ}
    (hU3 : ∀ y : FrPt Xo c (CAt σ), ∃ k, ∃ x : (U.X k).dom, ∃ t : Ix Dw → (CAt σ)ˣ, FrBor t (U.un k x) y)
    (hT : ∀ k x, FromTest (K := c.F) (fun S _ _ => FrPt Xo c S) (fun φ y z => FrMap φ y z) (U.un k x))
    (hF : WtField Xo c) {m : ℕ} (fs : Fin m → Rul Xo c) (hfs : ∀ i, fs i ∈ sec Xo c a n) (g : Fin m → ℂ)
    (hrel : ∀ k (x : (U.X k).dom), ∑ i, g i * toC (evR Xo c (fs i) (U.un k x)) = 0)
    (z : FrPt Xo c (CAt σ)) (hz : FromTest (K := c.F) (fun S _ _ => FrPt Xo c S) (fun φ y z => FrMap φ y z) z) :
    ∑ i, g i * toC (evR Xo c (fs i) z) = 0 := by sorry
