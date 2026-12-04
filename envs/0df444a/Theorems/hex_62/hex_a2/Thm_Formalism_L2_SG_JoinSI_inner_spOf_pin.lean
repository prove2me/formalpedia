-- Prove2me | Theorems.hex_62.hex_a2.Thm_Formalism_L2_SG_JoinSI_inner_spOf_pin
-- name    : Formalism.L2.SG.JoinSI.inner_spOf_pin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:04:06.25004+00:00
-- url     : https://prove2.me/theorems/62a230df-a69b-5d87-a26e-c7197aee410e
-- title:
--   Join SI: inner sp Of pin
-- statement:
--   The Join SI construction uses the inner sp Of pin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/JoinSI.lean#L242-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/JoinSI.lean#L242-L261

import Mathlib
import Definitions.hex_15.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KerSideCut
import Definitions.hex_11.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_STiesR
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_21.hex_65.Def_Formalism_LocalToGlobal_IndefiniteReal_SpOfRwRange
import Definitions.hex_48.hex_ef.Def_Formalism_LocalToGlobal_IndefiniteReal_TrISepWith
import Definitions.hex_c5.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_JoinSI
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_57.hex_63.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_mem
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
open scoped InnerProductSpace
open MeasureTheory Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.RowDict Formalism.L2.SG.ColDict Formalism.L2.SG.KerJoinS Formalism.L2.SG.KerSideCut Formalism.IndefR.Cx Formalism.L2.Indef
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.JoinSI
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.Cx

theorem Formalism.L2.SG.JoinSI.inner_spOf_pin {D : D7} {X : HidaSetting D} (s : Bool) {Bs : DefBase D.what₂.LL} {Df : DefSide Bs} (Dc : DefCols Df)
    (hK : X.LevelSubgroupCharacter) (Gd : GoodOp X) (wdD : Dc.Mem → D.what₂.Word) (pw : ∀ x, PerW X hK (wdD x))
    (bR : ∀ x, Fin (Dc.a x) → (D.mem (wdD x)).A.Mram) (x : Dc.Mem) (v : Formalism.IndefR.Links.Tw s (HHX X))
    (c : Fin (Dc.a x) → ℂ) (G : GoodOp X) (F : EEC X G) (κ₀ : ℂ)
    (hv : Formalism.IndefR.Links.Tw.out v = κ₀ • conjHH X G F) (T : Cu X (wdD x) hK)
    (hT : colDictL X (pw x).Tr hK T =
      (((ramCrd (bR x) c : (D.mem (wdD x)).A.Mu0)) : (D.mem (wdD x)).C.cls 0 → (D.mem (wdD x)).C.Y 0 → ℂ)) :
    ⟪v, (spOf s Dc hK Gd wdD pw bR).Pu x (cjv s c)⟫_ℂ =
      Formalism.IndefR.Links.cj s (starRingEnd ℂ κ₀ * ⟪((conjHH X G F : HHX X) : L2X X), PuFun X (wdD x) hK (pw x).Dt T⟫_ℂ) := by sorry
