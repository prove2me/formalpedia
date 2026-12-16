-- Prove2me | Theorems.hex_4c.hex_0f.Thm_Formalism_L2_KerInert_SecondKernelProjection_rdJ_of_isValV
-- name    : Formalism.L2.KerInert.SecondKernelProjection.rdJ_of_isValV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:55:15.515143+00:00
-- url     : https://prove2.me/theorems/4c0ff434-c2a0-54a7-b3fb-a0e5d51adc99
-- title:
--   Second Kernel Projection: rd J of is Val V
-- statement:
--   The Second Kernel Projection construction uses the rd J of is Val V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SecondKernelProjection.lean#L123-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SecondKernelProjection.lean#L123-L137

import Definitions.hex_e0.hex_40.Def_Formalism_LocalToGlobal_InertKernelTheory_ProjRSurj
import Definitions.hex_ed.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelProjection
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_be.hex_76.Thm_Formalism_MainNotions_OrbitPlaces_KG_loc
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
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.SecondKernelProjection
open Formalism.MainNotions.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Classical
open Formalism.BasicNotions Formalism.MainNotions.G.CmpJ Formalism.L2.G
variable {D : D7} {c : LatCmp D} {Tw : TwForms D} {u : D.what₂.Word} {μ : D.what₂.Tup} {w : D.what₂.places.Pl}
  {h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} {Fl : Fills (D.gat u w h)} {Lv : Levels Fl}

theorem Formalism.L2.KerInert.SecondKernelProjection.rdJ_of_isValV (I : CmpJIn Tw u μ w h Lv) (hC : OnChain I) (H : CmpJHyp c I) (hS : BlockRationalityField) {Kc : Type} [Field Kc]
    (ι : ℂ →+* Kc) (j : ℕ) (hj : j + 1 ≤ D.R.m) (c' : Lv.comp (j + 1)) (L' : (Fl.Pj (j + 1)).Tup) (hL' : (Fl.Pj (j + 1)).IsLatTup L')
    (φ : (D.chTw u μ).cls (j + 1) → (D.chTw u μ).Y (j + 1) → ℂ) (Q : XR (Fl.Pj (j + 1)) ℂ)
    (hQ : IsValV ((I.at' j hj).st.K ((I.at' j hj).st.eC.symm c').1).lev (embT D)
      ((I.at' j hj).st.charts.gat ((I.at' j hj).st.eC.symm c').1) ((I.at' j hj).st.loc ((I.at' j hj).st.eC.symm c').1)
      (I.at' j hj).st.pos (nrmR (I.at' j hj).st ((I.at' j hj).st.eC.symm c').1)
      ((I.at' j hj).st.K ((I.at' j hj).st.eC.symm c').1).y (trC (hC j hj) (j + 1) φ) ((I.at' j hj).st.eC.symm c').2 L' Q) :
    rdJ I hC ι j c' L' φ = MvPolynomial.map ι Q := by sorry
