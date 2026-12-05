-- Prove2me | Theorems.hex_c3.hex_6c.Thm_WeilConjectures_CurveTrace_Nonreduced_supportedTrace_stalk_eq_sum_source_lengths
-- name    : WeilConjectures.CurveTrace.Nonreduced.supportedTrace_stalk_eq_sum_source_lengths
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T15:26:24.092738+00:00
-- url     : https://prove2.me/theorems/c36cc488-706b-5737-b386-c6046fd4f0c4
-- title:
--   On stalks, the supported trace sums over the fibre with the lengths of the local rings
-- statement:
--   Let $j:U\to P$ be an open immersion, $p:P\to S$ finite with $pj$ flat of finite presentation, $K$ algebraically closed, $s:\operatorname{Spec}K\to S$ and $F$ a sheaf on $S$. The stalk at $s$ of the supported trace $p_*j_!(pj)^*F\to F$ is $\sum_t\ell_t\cdot c_t$, the sum over the points $t$ of the geometric fibre of $pj$ over $s$, with $\ell_t$ the length of the local ring of $U\times_S\operatorname{Spec}K$ at $t$ and $c_t$ the component at $t$.
--   `supportedStalkComponent j p s F t` is the component, indexed by a point $t$ of the geometric fibre of $pj$ over $s$, of the stalk at $s$ of $p_*j_!(pj)^*F$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, Proposition 6.2.2, p. 262; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 6.2.3.1, p. 264. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Definitions.hex_c2.hex_41.Def_WeilConjectures_Etale_TraceFlatSupportTraceHeavy
import Mathlib

open WeilConjectures WeilConjectures.CurveTrace WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat

theorem WeilConjectures.CurveTrace.Nonreduced.supportedTrace_stalk_eq_sum_source_lengths {U P S : Scheme.{0}} (j : U ⟶ P)
    [IsOpenImmersion j] (p : P ⟶ S) [IsFinite p] [Flat (j ≫ p)]
    [LocallyOfFinitePresentation (j ≫ p)] {K : Type} [Field K] [IsAlgClosed K]
    (s : Spec (.of K) ⟶ S) (F : SmallEtaleAbelianSheaf S) :
    (Scheme.pointSmallEtale s).sheafFiber.map ((supportedTrace j p).app F) =
      ∑ᶠ t : FibPt (j ≫ p) s,
        let Z := pullback (j ≫ p) s
        let a := (geometricLift (j ≫ p) s t ≫ (pullbackSymmetry s (j ≫ p)).hom) default
        (Module.length (Z.presheaf.stalk a) (Z.presheaf.stalk a)).toNat •
          supportedStalkComponent j p s F ⟨t.val ≫ j, by rw [Category.assoc, t.property]⟩ := by sorry
