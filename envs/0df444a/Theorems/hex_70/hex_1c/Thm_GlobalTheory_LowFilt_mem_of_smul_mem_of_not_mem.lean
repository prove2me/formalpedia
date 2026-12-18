-- Prove2me | Theorems.hex_70.hex_1c.Thm_GlobalTheory_LowFilt_mem_of_smul_mem_of_not_mem
-- name    : GlobalTheory.LowFilt.mem_of_smul_mem_of_not_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T00:22:43.19936+00:00
-- url     : https://prove2.me/theorems/701ca843-2f37-54ce-ae29-2e7e03513687
-- title:
--   Low Filt: mem of smul mem of not mem
-- statement:
--   The Low Filt construction uses the mem of smul mem of not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOppositeSubmoduleImprovedModPrimeOfNeConj.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOppositeSubmoduleImprovedModPrimeOfNeConj.lean#L31-L37

import Mathlib
import Definitions.hex_59.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHostUnitAddConjEqOne
import Definitions.hex_09.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearFormFactorThroughTraceGenerator
import Definitions.hex_57.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOppositeSubmoduleImprovedModPrimeOfNeConj
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LowDat GlobalTheory.LowFilt
open GlobalTheory GlobalTheory.LowFilt

theorem GlobalTheory.LowFilt.mem_of_smul_mem_of_not_mem {O X : Type} [CommRing O] [AddCommGroup X] [Module O X] {I : Ideal O}
    (hI : I.IsMaximal) (N : Submodule O X) {c : O} (hc : c ∉ I) {x : X} (hx : c • x ∈ N ⊔ I • (⊤ : Submodule O X)) :
    x ∈ N ⊔ I • (⊤ : Submodule O X) := by sorry
