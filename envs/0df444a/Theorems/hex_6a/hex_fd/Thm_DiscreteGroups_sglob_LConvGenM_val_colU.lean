-- Prove2me | Theorems.hex_6a.hex_fd.Thm_DiscreteGroups_sglob_LConvGenM_val_colU
-- name    : DiscreteGroups.sglob.LConvGenM.val_colU
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:15:01.749064+00:00
-- url     : https://prove2.me/theorems/6afd5ecf-d7c0-550c-aab6-71d3ce5a8abd
-- title:
--   LConv Gen M: val col U
-- statement:
--   The LConv Gen M construction uses the val col U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/ColUSingleOfGe.lean#L44-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/ColUSingleOfGe.lean#L44-L44

import Definitions.hex_d0.hex_74.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsAvgNotMem
import Definitions.hex_4f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LongElementConjUnipotentRadical
import Definitions.hex_a9.hex_c0.Def_Development_DiscreteGroups_GlobalIrreducibility_ColUSingleOfGe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.Whittaker Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvGenM
variable {k : Type} [Field k] {n : ℕ}

theorem DiscreteGroups.sglob.LConvGenM.val_colU (j : ℕ) (c : Fin n → k) : (colU j c : Matrix (Fin n) (Fin n) k) = 1 + colM j c := by sorry
