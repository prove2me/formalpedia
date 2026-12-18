-- Prove2me | Theorems.hex_d6.hex_f3.Thm_Formalism_MainNotions_G_KAat_clsCharted1_atInTw
-- name    : Formalism.MainNotions.G.KAat.clsCharted1_atInTw
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:31:14.947669+00:00
-- url     : https://prove2.me/theorems/d6f34e86-1b29-512c-94c3-1bcb63b61200
-- title:
--   KAat: cls Charted1 at In Tw
-- statement:
--   The KAat construction uses the cls Charted1 at In Tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartedClasses/ClsCharted1AtInTw.lean#L46-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartedClasses/ClsCharted1AtInTw.lean#L46-L54

import Definitions.hex_73.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ValIntN
import Definitions.hex_e0.hex_20.Def_Formalism_SharpRestriction_GrowthBounds_TwistedLevelAgreement_StepInTwK
import Definitions.hex_bc.hex_79.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ClsCharted1AtInTw
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_0c.hex_5b.Thm_Formalism_MainNotions_G_KAat_IsCG_mem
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.KAat
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ
  Formalism.MainNotions.G.CmpJ.AgreeLv
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {Tw : TwForms D} {inQ : D.what₂.Tup → HeightOneSpectrum (𝓞 D.host.F) → Prop}
  {T : Formalism.L2.Herm.TwChTied D inQ} {Hc : Formalism.L2.Herm.HermColsCh D} {J : Formalism.L2.Herm.TwChJointS T Hc}
  {F : ∀ u, FormsTiedSym D u (Hc.Ch u) (Hc.chOf u)}
  {X0 : Formalism.L2.Herm.Herm0 D} {u : D.what₂.Word} {μ : D.what₂.Tup} {w : D.what₂.places.Pl}
  {h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} {Fl : Fills (D.gat u w h)} {Lv : Levels Fl}
variable (W : TwFormsTiedS D Tw T J F) (hμ : μ ≠ D.what₂.mu0)
  (dt : ∀ j (hj : j + 1 ≤ D.R.m) β, DetTie (W.ch u μ hμ (j + 1) (one_le j) hj β).lev)
  (Lc : ∀ j (_ : j + 1 ≤ D.R.m), LocIn X0 u w h Lv j (T.Ch u μ (j + 1)))
variable {W hμ dt Lc}

theorem Formalism.MainNotions.G.KAat.clsCharted1_atInTw {Gt : GatTies D} {c : LatCmp D} (X : LabIn ((atInTw W u μ hμ dt Lc).I Gt))
    (H : CmpJHyp c ((atInTw W u μ hμ dt Lc).I Gt)) (ch : ∀ j, Lv.comp j → T.Ch u μ j)
    (hch : ∀ j (hj : j + 1 ≤ D.R.m) a, ch (j + 1) a = ((Lc j hj).eC.symm a).1) : ClsCharted1 T (labAt X H) ch := by sorry
