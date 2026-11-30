-- Prove2me | Theorems.hex_b0.hex_99.Thm_GlobalTheory_CayleyTens_gram_cayley
-- name    : GlobalTheory.CayleyTens.gram_cayley
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:40:29.593368+00:00
-- url     : https://prove2.me/theorems/b0991eb0-04d4-5c11-aa2a-7583c5443037
-- title:
--   Cayley Tens: gram cayley
-- statement:
--   The Cayley Tens construction uses the gram cayley property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/DualTensorCayleyWeighted.lean#L22-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/DualTensorCayleyWeighted.lean#L22-L31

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

theorem GlobalTheory.CayleyTens.gram_cayley {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool} {Q : Mx k r}
    (hQ : PI.UpqRep.IsCayleyU k r ε Q) (i j : Fin (2 * r + k + 1)) :
    ∑ d, (if ε d then (1 : ℂ) else -1) * ((starRingEnd ℂ) (Q⁻¹ i d) * Q⁻¹ j d) = Formalism.QuantumDeterminants.Hpk k r i j := by sorry
