-- Prove2me | Theorems.hex_6c.hex_56.Thm_P2M_GlobalTheory_EqCovol_FullLevel_herm_smul_left___8831a4175004
-- name    : P2M_GlobalTheory_EqCovol_FullLevel_herm_smul_left___8831a4175004
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T01:05:10.247614+00:00
-- url     : https://prove2.me/theorems/6c560f08-6156-545a-8086-7a53f475b65e
-- title:
--   P2 M Global Theory Eq Covol Full Level herm smul left   8831a4175004: P2 M Global Theory Eq Covol Full Level herm smul left   8831a4175004
-- statement:
--   The P2 M Global Theory Eq Covol Full Level herm smul left   8831a4175004 construction uses the P2 M Global Theory Eq Covol Full Level herm smul left   8831a4175004 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemFullLevelGroupIffCongruenceLcm.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemFullLevelGroupIffCongruenceLcm.lean#L22-L24

import Mathlib
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_f3.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualTr
import Definitions.hex_08.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemFullLevelGroupIffCongruenceLcm
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.EqCovol GlobalTheory.EqCovol.FullLevel
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem P2M_GlobalTheory_EqCovol_FullLevel_herm_smul_left___8831a4175004 {r : ℕ} (G : Matrix (Fin r) (Fin r) E) (c : E) (u y : Fin r → E) :
    herm G (c • u) y = c * herm G u y := by sorry

alias «GlobalTheory».«EqCovol».«FullLevel».«herm_smul_left''» := P2M_GlobalTheory_EqCovol_FullLevel_herm_smul_left___8831a4175004
