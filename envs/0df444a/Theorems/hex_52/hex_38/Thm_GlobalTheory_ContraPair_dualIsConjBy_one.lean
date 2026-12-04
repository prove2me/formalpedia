-- Prove2me | Theorems.hex_52.hex_38.Thm_GlobalTheory_ContraPair_dualIsConjBy_one
-- name    : GlobalTheory.ContraPair.dualIsConjBy_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:25:05.093569+00:00
-- url     : https://prove2.me/theorems/523898dd-64d7-5f1b-9237-b4191d4da7e7
-- title:
--   Contra Pair: dual Is Conj By one
-- statement:
--   The Contra Pair construction uses the dual Is Conj By one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/DualIsConjByOne.lean#L50-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/DualIsConjByOne.lean#L50-L51

import Mathlib
import Definitions.hex_05.hex_b3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousAdeleNorm_803c53859f43b0b6
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualIsConjByOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.ContraPair
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {a : ℕ}

theorem GlobalTheory.ContraPair.dualIsConjBy_one (π : CuspSub L a) : DualIsConjBy π 1 ↔ DualIsConj π := by sorry
