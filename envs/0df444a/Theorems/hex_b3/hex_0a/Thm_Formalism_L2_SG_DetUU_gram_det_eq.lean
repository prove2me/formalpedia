-- Prove2me | Theorems.hex_b3.hex_0a.Thm_Formalism_L2_SG_DetUU_gram_det_eq
-- name    : Formalism.L2.SG.DetUU.gram_det_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:41:53.869602+00:00
-- url     : https://prove2.me/theorems/b30a39bd-3069-57e4-8d2d-17388e8fa484
-- title:
--   Det UU: gram det eq
-- statement:
--   The Det UU construction uses the gram det eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/GramDeterminantOfGenericIndex.lean#L106-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/GramDeterminantOfGenericIndex.lean#L106-L140

import Mathlib
import Definitions.hex_ad.hex_04.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopsTies
import Definitions.hex_31.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_GramDeterminantOfGenericIndex
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_ee.hex_76.Thm_Formalism_HermitianLattices_Ext_L3_BallB_gram_det_eq
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_1a.hex_09.Thm_Formalism_MainNotions_BridgeLemma_gram_det_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.DetUU
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ} {T T' : E}
open Formalism.MainNotions.S

theorem Formalism.L2.SG.DetUU.gram_det_eq (F : FlagG S r T) (F' : FlagG S r T') (hB : (Zhat F F').det ≠ 0) :
    ∃ s : E, s * s = 1 ∧ (gramCat F F').det = s * Gflag F F' := by sorry
