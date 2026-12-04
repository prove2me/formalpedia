-- Prove2me | Theorems.hex_91.hex_d9.Thm_Formalism_L2_G_finite_classSet_lev
-- name    : Formalism.L2.G.finite_classSet_lev
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:46:38.928143+00:00
-- url     : https://prove2.me/theorems/91d92239-1f01-53d0-bad0-15b301a1f6d5
-- title:
--   G: finite class Set lev
-- statement:
--   The G construction uses the finite class Set lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelCharts/FiniteClassSetOfFiniteIndex.lean#L224-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelCharts/FiniteClassSetOfFiniteIndex.lean#L224-L244

import Definitions.hex_fa.hex_ed.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_LevelWithoutExtraPlaces
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_0c.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_FiniteClassSetOfFiniteIndex
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]

theorem Formalism.L2.G.finite_classSet_lev (hc : CMData F E) (S : HSpace E) (hs : S.SigOK) (hd : S.IsDefinite)
    (Lb : Submodule (𝓞 E) (Fin S.rank → E)) (hfin : Module.Finite (𝓞 E) Lb)
    (hspan : Submodule.span E (Lb : Set (Fin S.rank → E)) = ⊤)
    (U : Subgroup (GL (Fin S.rank) (E ⊗[F] FiniteAdeleRing (𝓞 F) F))) (hU : LevFinIdx hc S Lb U) :
    Finite (ClassSet (Formalism.L2.Herm.UFin hc S) (U.subgroupOf (Formalism.L2.Herm.UAf hc S))) := by sorry
