-- Prove2me | Theorems.hex_c4.hex_c9.Thm_Formalism_L2_SG_Pf_ColDictPf_rieszVector_rat
-- name    : Formalism.L2.SG.Pf.ColDictPf.rieszVector_rat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:36:55.001031+00:00
-- url     : https://prove2.me/theorems/c4c952a8-0345-5f65-98b2-a19fb3dd0f28
-- title:
--   Col Dict Pf: riesz Vector rat
-- statement:
--   The Col Dict Pf construction uses the riesz Vector rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/ColDictPf.lean#L167-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/ColDictPf.lean#L167-L184

import Mathlib
import Definitions.hex_f6.hex_8f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ColDict
import Definitions.hex_a2.hex_b5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ColDictValC
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_8a.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ColDictValCPf
import Definitions.hex_e9.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ColDictPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical InnerProductSpace TensorProduct ComplexOrder
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp Formalism.L2.SG.ColDict
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ColDictPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word) (hK : X.LevelSubgroupCharacter)

theorem Formalism.L2.SG.Pf.ColDictPf.rieszVector_rat (T : Cu X u hK) (γ : Gam X u) (h : Hfin X u) (κ : Ku X u hK) :
    shP X u T.1 (iotaF X u γ * h * (κ : Hfin X u)) =
      starRingEnd ℂ ((psiK X u hK κ : ℂˣ) : ℂ) • X.piU u (iotaI X u γ : X.B.I.Ginf) (shP X u T.1 h) := by sorry
