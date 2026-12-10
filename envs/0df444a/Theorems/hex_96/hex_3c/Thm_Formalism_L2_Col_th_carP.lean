-- Prove2me | Theorems.hex_96.hex_3c.Thm_Formalism_L2_Col_th_carP
-- name    : Formalism.L2.Col.th_carP
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T14:15:46.506337+00:00
-- url     : https://prove2.me/theorems/963cedf5-2e5a-55a0-9721-27be3084a7b5
-- title:
--   Col: th car P
-- statement:
--   The Col construction uses the th car P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoordLatticeSelfDualAuxiliary.lean#L69-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoordLatticeSelfDualAuxiliary.lean#L69-L75

import Definitions.hex_ab.hex_ca.Def_Formalism_LocalToGlobal_Columns_LevPackPSameCar
import Definitions.hex_84.hex_21.Def_Formalism_LocalToGlobal_Columns_LastVectorMemSpan
import Definitions.hex_83.hex_aa.Def_Formalism_LocalToGlobal_Columns_TiedXpU
import Definitions.hex_0f.hex_43.Def_Formalism_LocalToGlobal_Columns_CharactersLevelZeroAgree
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_CoordLatticeSelfDualAuxiliary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {d : ColDat} (a : ColArgs d) (hS : SpStd d.toColBase) (hH : HostHyp d) (hP : PtSurjP d)

theorem Formalism.L2.Col.th_carP (u : d.what₂.Word) :
    Formalism.L2.Forms.SameCar (CF.rankP (d.colRec a)) (Formalism.L2.Herm.crdLat d.sp.X' d.sp.X'.L0) (parabolicClassAgreement a hS hH hP u).lev.Lb
      (levelExponentAtT a hS hH hP u).levP.Uloc (parabolicClassAgreement a hS hH hP u).lev.Uloc
      (levelExponentAtT a hS hH hP u).levP.U (parabolicClassAgreement a hS hH hP u).lev.U
      (fun c => ((levelExponentAtT a hS hH hP u).clsP.y c).1) (fun c => ((parabolicClassAgreement a hS hH hP u).y c).1)
      (fun c t => ((levelExponentAtT a hS hH hP u).clsP.stabI c t).1) (fun c t => ((parabolicClassAgreement a hS hH hP u).stabI c t).1) := by sorry
