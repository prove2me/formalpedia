-- Prove2me | Theorems.hex_b7.hex_0c.Thm_GlobalTheory_UniModVec_cons_mem_uniM_iff_map_proj
-- name    : GlobalTheory.UniModVec.cons_mem_uniM_iff_map_proj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:40:01.359305+00:00
-- url     : https://prove2.me/theorems/b70c1b64-6fbb-5ce4-a661-53d7831ccbf2
-- title:
--   Uni Mod Vec: cons mem uni M iff map proj
-- statement:
--   The Uni Mod Vec construction uses the cons mem uni M iff map proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/ConsMemUniMIffMapSubSmul.lean#L25-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/ConsMemUniMIffMapSubSmul.lean#L25-L63

import Mathlib
import Definitions.hex_3c.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LinkExactAff
import Definitions.hex_12.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ConsMemUniMIffMapSubSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix
open GlobalTheory GlobalTheory.UniModVec

theorem GlobalTheory.UniModVec.cons_mem_uniM_iff_map_proj : ∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (φ : M →ₗ[R] R) (v : M), φ v = 1 → ∀ l : List M, (v :: l) ∈ uniM R M ↔ l.map (fun x => x - φ x • v) ∈ uniM R M := by sorry
