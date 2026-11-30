-- Prove2me | Theorems.hex_82.hex_ec.Thm_Formalism_L2_Pj_gfp_over_bc
-- name    : Formalism.L2.Pj.gfp_over_bc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:51:37.593122+00:00
-- url     : https://prove2.me/theorems/82ec8aaa-86a5-5cdc-83a9-ba983e0538cf
-- title:
--   Pj: gfp over bc
-- statement:
--   The Pj construction uses the gfp over bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/GenFrPf.lean#L57-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/GenFrPf.lean#L57-L61

import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_54.hex_ac.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPfB
import Definitions.hex_d8.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPfS
import Definitions.hex_17.hex_20.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Chart (JetR tvec tmap eigLat IsUnivChart)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable {L L' : Type} [Field L] [Field L'] [Algebra c.F L] [Algebra c.F L'] [Algebra L L']

theorem Formalism.L2.Pj.gfp_over_bc (htow : ∀ r : c.F, algebraMap c.F L' r = algebraMap L L' (algebraMap c.F L r))
    {x : Sp L ⟶ Xo.X} (hx0 : x ≫ Xo.s = sOf c L) : (spMap (algebraMap L L') ≫ x) ≫ Xo.s = sOf c L' := by sorry
