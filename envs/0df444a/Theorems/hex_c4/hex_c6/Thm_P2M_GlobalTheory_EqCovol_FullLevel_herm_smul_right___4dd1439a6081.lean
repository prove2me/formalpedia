-- Prove2me | Theorems.hex_c4.hex_c6.Thm_P2M_GlobalTheory_EqCovol_FullLevel_herm_smul_right___4dd1439a6081
-- name    : P2M_GlobalTheory_EqCovol_FullLevel_herm_smul_right___4dd1439a6081
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T01:04:24.543711+00:00
-- url     : https://prove2.me/theorems/c4c692f0-84d7-566f-a1c1-5f7b9d843f6d
-- title:
--   P2 M Global Theory Eq Covol Full Level herm smul right   4dd1439a6081: P2 M Global Theory Eq Covol Full Level herm smul right   4dd1439a6081
-- statement:
--   The P2 M Global Theory Eq Covol Full Level herm smul right   4dd1439a6081 construction uses the P2 M Global Theory Eq Covol Full Level herm smul right   4dd1439a6081 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemFullLevelGroupIffCongruenceLcm.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemFullLevelGroupIffCongruenceLcm.lean#L26-L30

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

theorem P2M_GlobalTheory_EqCovol_FullLevel_herm_smul_right___4dd1439a6081 {r : ℕ} (G : Matrix (Fin r) (Fin r) E) (c : E) (x v : Fin r → E) :
    herm G x (c • v) = cc c * herm G x v := by sorry

alias «GlobalTheory».«EqCovol».«FullLevel».«herm_smul_right''» := P2M_GlobalTheory_EqCovol_FullLevel_herm_smul_right___4dd1439a6081
