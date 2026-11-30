-- Prove2me | Theorems.hex_58.hex_47.Thm_GlobalTheory_CayleyTens_gram_symm
-- name    : GlobalTheory.CayleyTens.gram_symm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:42:05.621991+00:00
-- url     : https://prove2.me/theorems/5847aacc-f3f5-5408-b244-cebbd3e88905
-- title:
--   Cayley Tens: gram symm
-- statement:
--   The Cayley Tens construction uses the gram symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/DualTensorCayleyWeighted.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/DualTensorCayleyWeighted.lean#L12-L20

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_7a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DualTensorCayleyCompatibleStatement
import Definitions.hex_0c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DualTensorCayleyWeighted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CayleyTens

theorem GlobalTheory.CayleyTens.gram_symm (k r : ℕ) (i j : Fin (2 * r + k + 1)) :
    PI.UpqRep.Hpk k r j i = Formalism.QuantumDeterminants.Hpk k r i j := by sorry
