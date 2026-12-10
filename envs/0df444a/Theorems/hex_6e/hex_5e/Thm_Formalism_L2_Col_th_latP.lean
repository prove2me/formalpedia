-- Prove2me | Theorems.hex_6e.hex_5e.Thm_Formalism_L2_Col_th_latP
-- name    : Formalism.L2.Col.th_latP
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T14:19:14.211809+00:00
-- url     : https://prove2.me/theorems/6e5e6acd-ab06-563f-94d3-63dbf94d613d
-- title:
--   Col: th lat P
-- statement:
--   The Col construction uses the th lat P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoordLatticeSelfDualAuxiliary.lean#L77-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoordLatticeSelfDualAuxiliary.lean#L77-L80

import Definitions.hex_ab.hex_ca.Def_Formalism_LocalToGlobal_Columns_LevPackPSameCar
import Definitions.hex_84.hex_21.Def_Formalism_LocalToGlobal_Columns_LastVectorMemSpan
import Definitions.hex_83.hex_aa.Def_Formalism_LocalToGlobal_Columns_TiedXpU
import Definitions.hex_0f.hex_43.Def_Formalism_LocalToGlobal_Columns_CharactersLevelZeroAgree
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_CoordLatticeSelfDualAuxiliary
import Theorems.hex_ba.hex_b6.Thm_Formalism_L2_Col_Val_lat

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

theorem Formalism.L2.Col.th_latP (u : d.what₂.Word) (c : PCl d) :
    (parabolicClassAgreement a hS hH hP u).lat c = ((levelExponentAtT a hS hH hP u).lattice₂ c).map
      ((CF.crdP (d.colRec a) : d.sp.X'.V →ₗ[d.host.E] (Fin (d.R.N d.R.m - 1) → d.host.E)).restrictScalars (𝓞 d.host.E)) := by sorry
