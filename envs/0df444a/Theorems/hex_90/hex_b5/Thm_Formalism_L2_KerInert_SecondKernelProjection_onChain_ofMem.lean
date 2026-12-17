-- Prove2me | Theorems.hex_90.hex_b5.Thm_Formalism_L2_KerInert_SecondKernelProjection_onChain_ofMem
-- name    : Formalism.L2.KerInert.SecondKernelProjection.onChain_ofMem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:39:52.919498+00:00
-- url     : https://prove2.me/theorems/90b56394-09f2-5834-b5ab-23ae4fbe4c53
-- title:
--   Second Kernel Projection: on Chain of Mem
-- statement:
--   The Second Kernel Projection construction uses the on Chain of Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SecondKernelProjection.lean#L120-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SecondKernelProjection.lean#L120-L121

import Definitions.hex_e0.hex_40.Def_Formalism_LocalToGlobal_InertKernelTheory_ProjRSurj
import Definitions.hex_ed.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelProjection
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
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.SecondKernelProjection
open Formalism.MainNotions.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Classical
open Formalism.BasicNotions Formalism.MainNotions.G.CmpJ Formalism.L2.G
variable {D : D7} {c : LatCmp D} {Tw : TwForms D} {u : D.what₂.Word} {μ : D.what₂.Tup} {w : D.what₂.places.Pl}
  {h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} {Fl : Fills (D.gat u w h)} {Lv : Levels Fl}

theorem Formalism.L2.KerInert.SecondKernelProjection.onChain_ofMem (st : ∀ j (hj : j + 1 ≤ D.R.m), StepIn (D.fm u) (j + 1) hj (gatJ Lv (j + 1))) :
    OnChain (⟨fun j hj => StepAt.ofMem (st j hj)⟩ : CmpJIn Tw u D.what₂.mu0 w h Lv) := by sorry
