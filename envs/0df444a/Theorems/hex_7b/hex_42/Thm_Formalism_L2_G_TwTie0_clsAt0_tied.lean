-- Prove2me | Theorems.hex_7b.hex_42.Thm_Formalism_L2_G_TwTie0_clsAt0_tied
-- name    : Formalism.L2.G.TwTie0.clsAt0_tied
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:43:38.675864+00:00
-- url     : https://prove2.me/theorems/7b421d3f-9d6d-5b5c-be01-f78afae9a380
-- title:
--   Tw Tie0: cls At0 tied
-- statement:
--   The Tw Tie0 construction uses the cls At0 tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ClassLocalOfEq.lean#L76-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ClassLocalOfEq.lean#L76-L81

import Definitions.hex_15.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_LatticeMultiplicityLemmas_LatticeMultiplicityCheck_Retype
import Definitions.hex_43.hex_99.Def_Formalism_LocalToGlobal_GroupLattices_StdSubAtOfRing
import Definitions.hex_6e.hex_e9.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GramTotallyDefinite
import Definitions.hex_3a.hex_42.Def_Formalism_LocalToGlobal_GroupLattices_ClassLocalOfEq
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.TwTie0
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.G.TwTie0.clsAt0_tied {D : D7} {Gt : GatTies D} {c : LatCmp D} (Gd : GroupCompatibilityAll D Gt c)
    {inQ : D.what₂.Tup → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers D.host.F) → Prop}
    (T : Formalism.L2.Herm.TwChTied D inQ) {Gl : LatInst D} (Wl : WeilJacquetShalikaLaw.TwLoc D Gl) (μ : D.what₂.Tup)
    (u : D.what₂.Word) (w : D.what₂.places.Pl) (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) :
    Nonempty (ClsAt0 D u μ w h ((Wl.Yt μ).Lv u w h)) := by sorry
