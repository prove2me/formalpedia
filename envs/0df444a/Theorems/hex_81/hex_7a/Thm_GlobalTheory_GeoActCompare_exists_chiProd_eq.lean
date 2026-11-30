-- Prove2me | Theorems.hex_81.hex_7a.Thm_GlobalTheory_GeoActCompare_exists_chiProd_eq
-- name    : GlobalTheory.GeoActCompare.exists_chiProd_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:48:45.791161+00:00
-- url     : https://prove2.me/theorems/817a402c-d1e2-5a2a-b464-1b0c47508aa7
-- title:
--   Geo Act Compare: exists chi Prod eq
-- statement:
--   The Geo Act Compare construction uses the exists chi Prod eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorResIEqResS.lean#L101-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorResIEqResS.lean#L101-L111

import Mathlib
import Definitions.hex_56.hex_81.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TameInvariantLevelAction
import Definitions.hex_94.hex_07.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelLiftConditions
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GeoActCompare
open NumberField IsDedekindDomain Formalism.L2.DIV
open scoped TensorProduct
variable {E : Type} [Field E] [NumberField E] {I : Ideal (𝓞 E)} {Pg : Finset (Pl E)}

theorem GlobalTheory.GeoActCompare.exists_chiProd_eq {K : Type} [Field K] (hP : I = ∏ w ∈ Pg, w.asIdeal) (hle : ∀ w : ↥Pg, I ≤ w.1.asIdeal)
    (χ' : (𝓞 E ⧸ I)ˣ →* Kˣ) : ∃ χ, chiProd hle χ = χ' := by sorry
