-- Prove2me | Theorems.hex_79.hex_10.Thm_Formalism_L2_G_Cmp_locAt_actB
-- name    : Formalism.L2.G.Cmp.locAt_actB
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:55:42.010938+00:00
-- url     : https://prove2.me/theorems/7910bc8d-3bf0-5912-b3f0-87cb0b7b66d1
-- title:
--   Cmp: loc At act B
-- statement:
--   The Cmp construction uses the loc At act B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/RecAct.lean#L76-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/RecAct.lean#L76-L90

import Definitions.hex_43.hex_de.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_LatticeComparisonCompatible
import Definitions.hex_f3.hex_16.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CmpCMemFunMod
import Definitions.hex_bb.hex_0f.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_RecAct
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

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
variable {X : Formalism.L2.Herm.Herm0 D}
set_option maxHeartbeats 1000000

theorem Formalism.L2.G.Cmp.locAt_actB (u : D.what₂.Word) (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
    (B : GL (Fin D.R.k) D.host.E) (hB : FrRat X u w hg B) : (locAt X u w hg B).ActB := by sorry
