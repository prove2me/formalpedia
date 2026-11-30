-- Prove2me | Theorems.hex_76.hex_b8.Thm_GlobalTheory_FormalDeform_coeff_map_sum
-- name    : GlobalTheory.FormalDeform.coeff_map_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:23:23.998905+00:00
-- url     : https://prove2.me/theorems/76b884d3-c570-4a62-a8ca-e53f38ec2d65
-- title:
--   Formal Deform: coeff map sum
-- statement:
--   The Formal Deform construction uses the coeff map sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFormalDeformationPowerSeriesSolution.lean#L46-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFormalDeformationPowerSeriesSolution.lean#L46-L49

import Mathlib
import Definitions.hex_4a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowerSeriesCompletionEmbeddingStatement
import Definitions.hex_98.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeformMultipleZerosLinearFamilyStatement
import Definitions.hex_ef.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IterateDerivativeFunMulSubstLeibnizStatement
import Definitions.hex_85.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFormalDeformationPowerSeriesSolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.FormalDeform

theorem GlobalTheory.FormalDeform.coeff_map_sum {k A : Type} [Field k] [CommRing A] [Algebra k A] {m : ℕ}
    (σ : A →ₐ[k] PowerSeries k) (v : Fin m → A) (c : Fin m → k) (l : ℕ) :
    ∑ j, c j * PowerSeries.coeff l (σ (v j)) = PowerSeries.coeff l (σ (∑ j, c j • v j)) := by sorry
