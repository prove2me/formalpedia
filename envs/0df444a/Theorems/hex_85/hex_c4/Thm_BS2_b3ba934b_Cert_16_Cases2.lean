-- Prove2me | Theorems.hex_85.hex_c4.Thm_BS2_b3ba934b_Cert_16_Cases2
-- name    : BS2_b3ba934b_Cert_16_Cases2
-- status  : Proved
-- author  : @yousofy
-- created : 2026-10-27T20:32:21.120539+00:00
-- url     : https://prove2.me/theorems/85c462c3-47f5-4e39-b460-e5a0e2eb8d3a
-- title:
--   Sensitivity separation: Endpoint16RawProof2 finite_cases checkpoint
-- statement:
--   The exact finite numeric assertion from Endpoint16RawProof2. The interface exposes the statement independently of the original certificate proof source; its complete proof must be verified before any dependent goal is submitted.
-- source:
--   Attached verified checkpoint block_sensitivity_three_bounds; lean_project/Endpoint16RawProof2.lean; original SHA-256 ec2d4c7f9e58f3aecbe5b2d18087140b7a8b5ae560a22e93d0a48061fde4862c; campaign https://prove2.me/campaigns/block-sensitivity-vs-sensitivity

import Definitions.hex_6c.hex_2b.Def_BS2_b3ba934b_Endpoint16NumericData
import Definitions.hex_fa.hex_03.Def_BS2_b3ba934b_Endpoint16RawData
import Definitions.hex_4a.hex_f9.Def_BS2_b3ba934b_Cert_16_Aux2
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2000000
set_option maxHeartbeats 0
open ThreeBoundNumeric ThreeBoundFullProfile
open ThreeBoundMinmaxNumeric ThreeBoundMinmaxNumeric.Endpoint16

theorem BS2_b3ba934b_Cert_16_Cases2 : ∀ i j : Fin 16, i≤j →
    0<(recipe 2 j).tolerance → (recipe 2 j).tolerance≤2 →
    recipe 2 i=recipe 2 (BS2_b3ba934b_Cert_16_Aux2.representative2 (BS2_b3ba934b_Cert_16_Aux2.caseIndex2 i j)).1 ∧
    recipe 2 j=recipe 2 (BS2_b3ba934b_Cert_16_Aux2.representative2 (BS2_b3ba934b_Cert_16_Aux2.caseIndex2 i j)).2 ∧
    BS2_b3ba934b_Cert_16_Aux2.representativeBound2 (BS2_b3ba934b_Cert_16_Aux2.caseIndex2 i j)≤rawProfile2 (.a i j) := by sorry
