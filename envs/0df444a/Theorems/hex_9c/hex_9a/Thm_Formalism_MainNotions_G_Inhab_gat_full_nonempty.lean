-- Prove2me | Theorems.hex_9c.hex_9a.Thm_Formalism_MainNotions_G_Inhab_gat_full_nonempty
-- name    : Formalism.MainNotions.G.Inhab.gat_full_nonempty
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:57:57.425594+00:00
-- url     : https://prove2.me/theorems/9c9ab723-4da4-52da-96a1-31b948d25367
-- title:
--   Inhab: gat full nonempty
-- statement:
--   The Inhab construction uses the gat full nonempty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TensorLatticeBounds/ExampleFunctionModuleEqSpan.lean#L117-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TensorLatticeBounds/ExampleFunctionModuleEqSpan.lean#L117-L128

import Definitions.hex_8d.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataRank
import Definitions.hex_ee.hex_87.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_ExampleFunctionModuleEqSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Inhab
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
    [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}

theorem Formalism.MainNotions.G.Inhab.gat_full_nonempty (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (n' : ℕ) (h2 : 2 ≤ n') (he : Even n') :
    ∃ G : GAtP p, 1 ≤ G.P.nV ∧ G.P.r = 1 ∧ G.TrivStab ∧ G.FinClasses ∧ G.d = 1 ∧ G.dna = 1 ∧ G.Sandwich ∧
      ∀ v, G.P.n' v = n' ∧
        UnramifiedQuadraticSetting p (G.P.n' v) (G.P.W v) (G.P.Qq v) G.O G.Kf (G.P.ι v) (G.P.σ v) (G.P.j v) G.P.w ∧
        LPprime (W := G.P.W v) (Qq := G.P.Qq v) (O := G.O) (Kf := G.Kf) p (G.P.n' v) (G.P.ι v) (G.P.σ v) G.P.w G.P.r
          (G.P.lam0 v) 0 0 0 4 := by sorry
