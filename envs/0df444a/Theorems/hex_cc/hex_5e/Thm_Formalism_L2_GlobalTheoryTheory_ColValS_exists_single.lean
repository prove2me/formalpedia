-- Prove2me | Theorems.hex_cc.hex_5e.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_exists_single
-- name    : Formalism.L2.GlobalTheoryTheory.ColValS.exists_single
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T06:35:10.487061+00:00
-- url     : https://prove2.me/theorems/cc5e4a18-da99-56b7-bc37-49dc4d382cd8
-- title:
--   Col Val S: exists single
-- statement:
--   The Col Val S construction uses the exists single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/WeightLevelZeroEqOne.lean#L54-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/WeightLevelZeroEqOne.lean#L54-L60

import Definitions.hex_45.hex_f1.Def_Formalism_LocalToGlobal_GlobalTheory_ActAllCancelInv
import Definitions.hex_64.hex_46.Def_Formalism_LocalToGlobal_GlobalTheory_GramNDetNe
import Definitions.hex_a1.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_WeightLevelZeroEqOne
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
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
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms Formalism.MainNotions.GlobalTheoryTheory.Inhab
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} (T : Forms0 D u) (B : ColBase D u)
open Classical

theorem Formalism.L2.GlobalTheoryTheory.ColValS.exists_single (hst : ∀ c, Subsingleton ((D.mem u).C.stab 0 c)) (x : ((D.fm u).lat 0).V) (c : (D.mem u).C.cls 0) :
    ∃ xc, co0 T xc = Pi.single c (co0 T x c) := by sorry
