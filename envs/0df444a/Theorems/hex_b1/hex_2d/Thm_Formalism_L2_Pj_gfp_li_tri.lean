-- Prove2me | Theorems.hex_b1.hex_2d.Thm_Formalism_L2_Pj_gfp_li_tri
-- name    : Formalism.L2.Pj.gfp_li_tri
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:30:22.246208+00:00
-- url     : https://prove2.me/theorems/b12dba5c-1617-5f82-b1fc-b2f499ef3810
-- title:
--   Pj: gfp li tri
-- statement:
--   The Pj construction uses the gfp li tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/GenFrPf.lean#L16-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/GenFrPf.lean#L16-L33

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

theorem Formalism.L2.Pj.gfp_li_tri {K : Type} [Field K] {m n : ℕ} (M : Fin m → Fin m → K) (hdiag : ∀ i, M i i = 1)
    (hlow : ∀ i j, j < i → M i j = 0) (e : Fin m → Fin n → K) (he : LinearIndependent K e) :
    LinearIndependent K (fun i => ∑ j, M i j • e j) := by sorry
