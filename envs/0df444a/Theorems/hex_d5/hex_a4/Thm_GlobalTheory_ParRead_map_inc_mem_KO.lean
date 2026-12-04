-- Prove2me | Theorems.hex_d5.hex_a4.Thm_GlobalTheory_ParRead_map_inc_mem_KO
-- name    : GlobalTheory.ParRead.map_inc_mem_KO
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:28:34.089478+00:00
-- url     : https://prove2.me/theorems/d5a42c8d-ef1a-53fa-b66b-b590d2fd97e6
-- title:
--   Par Read: map inc mem KO
-- statement:
--   The Par Read construction uses the map inc mem KO property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsParahoricTypeVectorOfBlockTypeVectorPadicIso.lean#L53-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsParahoricTypeVectorOfBlockTypeVectorPadicIso.lean#L53-L58

import Mathlib
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_0d.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTypeGroupBlockLift
import Definitions.hex_72.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsParahoricTypeVectorOfBlockTypeVectorPadicIso
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.SerSys
noncomputable section
open GlobalTheory GlobalTheory.ParRead
open ValuativeRel Matrix
variable {g : ℕ} [Fact g.Prime] {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

theorem GlobalTheory.ParRead.map_inc_mem_KO {e : ℚ_[g] ≃+* F} (he : Continuous e) {n : ℕ} (k : GL (Fin n) ℤ_[g]) :
    Matrix.GeneralLinearGroup.map e.toRingHom (inc g n k) ∈ GlobalTheory.SplitWeil.KO F (Fin n) := by sorry
