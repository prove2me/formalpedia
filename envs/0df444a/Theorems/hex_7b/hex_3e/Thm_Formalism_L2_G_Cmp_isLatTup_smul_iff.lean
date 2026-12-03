-- Prove2me | Theorems.hex_7b.hex_3e.Thm_Formalism_L2_G_Cmp_isLatTup_smul_iff
-- name    : Formalism.L2.G.Cmp.isLatTup_smul_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T05:28:16.186045+00:00
-- url     : https://prove2.me/theorems/7b3e96c4-9986-5f5e-9cf3-8a1e3993d1af
-- title:
--   Cmp: is Lat Tup smul iff
-- statement:
--   The Cmp construction uses the is Lat Tup smul iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/IsLatTupSmulIff.lean#L10-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/IsLatTupSmulIff.lean#L10-L30

import Definitions.hex_f7.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ValUniqOf
import Definitions.hex_99.hex_c5.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_IsLatTupSmulIff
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
open Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct

theorem Formalism.L2.G.Cmp.isLatTup_smul_iff {p : ℕ} {G : GAtP p} (i : G.comp) (γ : (G.lev i).Γ) (L : G.P.Tup) :
    G.P.IsLatTup ((G.lev i).smul γ L) ↔ G.P.IsLatTup L := by sorry
