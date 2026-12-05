-- Prove2me | Theorems.hex_7d.hex_4f.Thm_GlobalTheory_T_isParahoricTypeVector_of_blockTypeVector_padic_iso
-- name    : GlobalTheory.T.isParahoricTypeVector_of_blockTypeVector_padic_iso
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:39:17.838456+00:00
-- url     : https://prove2.me/theorems/7d4f0ae1-ddd0-574a-8ef2-c5b7f0d91af0
-- title:
--   T: is Parahoric Type Vector of block Type Vector padic iso
-- statement:
--   The T construction uses the is Parahoric Type Vector of block Type Vector padic iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsParahoricTypeVectorOfBlockTypeVectorPadicIsoStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsParahoricTypeVectorOfBlockTypeVectorPadicIsoStatement.lean#L9-L10

import Mathlib
import Definitions.hex_72.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsParahoricTypeVectorOfBlockTypeVectorPadicIso
import Mathlib
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_0d.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTypeGroupBlockLift
import Definitions.hex_f7.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsParahoricTypeVectorOfBlockTypeVectorPadicIsoStatement
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.SerSys
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isParahoricTypeVector_of_blockTypeVector_padic_iso : ∀ (g : ℕ) [Fact g.Prime] (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (e : ℚ_[g] ≃+* F), Continuous e → ∀ (ξ : Fˣ →* ℂˣ) (χ : (ZMod g)ˣ →* ℂˣ), TamePart (ξ.comp (Units.map e.toMonoidHom)) χ → ∀ (r t : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GL (Fin (r + t)) F) V) (u : V), GlobalTheory.SplitRead.IsBlockVec ξ ρ u → IsParVec (ρ.comp (Matrix.GeneralLinearGroup.map e.toRingHom)) r t χ u := by sorry
