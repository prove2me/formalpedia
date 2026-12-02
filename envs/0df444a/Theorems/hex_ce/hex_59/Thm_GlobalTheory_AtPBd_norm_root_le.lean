-- Prove2me | Theorems.hex_ce.hex_59.Thm_GlobalTheory_AtPBd_norm_root_le
-- name    : GlobalTheory.AtPBd.norm_root_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:08:59.139154+00:00
-- url     : https://prove2.me/theorems/ce5935c1-876e-5788-8980-641cc6b34405
-- title:
--   At PBd: norm root le
-- statement:
--   The At PBd construction uses the norm root le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedOrbitNormBounds.lean#L37-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedOrbitNormBounds.lean#L37-L69

import Mathlib
import Definitions.hex_c2.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SigmaSplitSymmInl
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_4b.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapInclKMemTwCentResOne
import Definitions.hex_c7.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedNormProductIterateTwistedConj
import Definitions.hex_b4.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigIterateApply
import Definitions.hex_69.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigResIterateEqSelf
import Definitions.hex_3f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitNormBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.AtPBd
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.AtPBd.norm_root_le {n : ℕ} {M : Matrix (Fin n) (Fin n) (PadicAlgCl p)} {c : ℝ} (hM : EBd M c) (hc : 0 ≤ c)
    {μ : PadicAlgCl p} (hμ : M.charpoly.IsRoot μ) : ‖μ‖ ≤ c := by sorry
