-- Prove2me | Theorems.hex_a6.hex_27.Thm_Formalism_L2_G_Cmp_gramN_zero
-- name    : Formalism.L2.G.Cmp.gramN_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:58:10.612224+00:00
-- url     : https://prove2.me/theorems/a6270ddf-7a20-5fc8-b2f8-d46b98e06c9f
-- title:
--   Cmp: gram N zero
-- statement:
--   The Cmp construction uses the gram N zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/RecAct.lean#L63-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/RecAct.lean#L63-L64

import Definitions.hex_43.hex_de.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_LatticeComparisonCompatible
import Definitions.hex_f3.hex_16.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CmpCMemFunMod
import Definitions.hex_bb.hex_0f.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_RecAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.G.Cmp.gramN_zero (D : D7) (x y : Fin (D.R.N 0)) :
    gramN D 0 (Nat.zero_le _) x y = D.sp.gram0 (Fin.cast (rank_eq_first_level D.R).symm x) (Fin.cast (rank_eq_first_level D.R).symm y) := by sorry
