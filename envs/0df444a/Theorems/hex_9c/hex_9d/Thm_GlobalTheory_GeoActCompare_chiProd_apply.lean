-- Prove2me | Theorems.hex_9c.hex_9d.Thm_GlobalTheory_GeoActCompare_chiProd_apply
-- name    : GlobalTheory.GeoActCompare.chiProd_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:16:31.576593+00:00
-- url     : https://prove2.me/theorems/9c9ddadd-c803-5ea0-9256-7240e40deef8
-- title:
--   Geo Act Compare: chi Prod apply
-- statement:
--   The Geo Act Compare construction uses the chi Prod apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorResIEqResS.lean#L97-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorResIEqResS.lean#L97-L99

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

theorem GlobalTheory.GeoActCompare.chiProd_apply {K : Type} [Field K] (hle : ∀ w : ↥Pg, I ≤ w.1.asIdeal) (χ : ∀ w : ↥Pg, (kP w.1)ˣ →* Kˣ)
    (u : (𝓞 E ⧸ I)ˣ) : chiProd hle χ u = ∏ w : ↥Pg, χ w (Units.map (Ideal.Quotient.factor (hle w)).toMonoidHom u) := by sorry
