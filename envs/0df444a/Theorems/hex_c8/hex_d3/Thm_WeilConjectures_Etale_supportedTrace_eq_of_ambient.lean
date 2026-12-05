-- Prove2me | Theorems.hex_c8.hex_d3.Thm_WeilConjectures_Etale_supportedTrace_eq_of_ambient
-- name    : WeilConjectures.Etale.supportedTrace_eq_of_ambient
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T15:26:24.080566+00:00
-- url     : https://prove2.me/theorems/c8d3934d-a66a-509c-9be4-459497c3ad3f
-- title:
--   The trace with supports depends only on the map to the ambient pushforward
-- statement:
--   Let $j:U\to P$ and $j':U'\to P$ be open immersions over a finite $p:P\to Y$ with $pj$ and $pj'$ flat of finite presentation. If a natural transformation $m:p_*j'_!(pj')^*\to p_*j_!(pj)^*$ is compatible with the maps to the ambient functor ($m$ followed by `supportedToAmbient j p` equals `supportedToAmbient j' p`), then $\operatorname{tr}_{j',p}=m$ followed by $\operatorname{tr}_{j,p}$ (`supportedTrace`).
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 6.2.2–6.2.3, pp. 262–264. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Definitions.hex_c2.hex_41.Def_WeilConjectures_Etale_TraceFlatSupportTraceHeavy
import Mathlib

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.supportedTrace_eq_of_ambient {U U' P Y : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    (j' : U' ⟶ P) [IsOpenImmersion j'] (p : P ⟶ Y) [IsFinite p] [Flat (j ≫ p)]
    [LocallyOfFinitePresentation (j ≫ p)] [Flat (j' ≫ p)] [LocallyOfFinitePresentation (j' ≫ p)]
    (m : (smallEtalePullback (j' ≫ p) ⋙ shriek j') ⋙ smallEtalePushforward p ⟶
      (smallEtalePullback (j ≫ p) ⋙ shriek j) ⋙ smallEtalePushforward p)
    (hm : m ≫ supportedToAmbient j p = supportedToAmbient j' p) :
    supportedTrace j' p = m ≫ supportedTrace j p := by sorry
