-- Prove2me | Theorems.hex_a4.hex_c3.Thm_Formalism_L2_Pj_CompSplitPfB_cspB_idem_field_zero
-- name    : Formalism.L2.Pj.CompSplitPfB.cspB_idem_field_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:39:51.574133+00:00
-- url     : https://prove2.me/theorems/a4c347b7-c541-5cfa-b27b-120625970b1c
-- title:
--   Comp Split Pf B: csp B idem field zero
-- statement:
--   The Comp Split Pf B construction uses the csp B idem field zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/CompSplitPfB.lean#L124-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/CompSplitPfB.lean#L124-L131

import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_09.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PetersonNormSubspace
import Definitions.hex_84.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompFin
import Definitions.hex_ec.hex_1c.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfA
import Definitions.hex_31.hex_45.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.CompSplitPfB
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable (C : Set (Xo.XF c)) (hC : IsClopen C)

theorem Formalism.L2.Pj.CompSplitPfB.cspB_idem_field_zero {K' : Type} [Field K'] [Algebra c.F K'] (x : Sp K' ⟶ Xo.X)
    (hx : x ≫ Xo.s = sOf c K') (q : PrimeSpectrum K') (hq : cspB_lift x hx q ∉ C) :
    cspB_idem C hC x hx = 0 := by sorry
