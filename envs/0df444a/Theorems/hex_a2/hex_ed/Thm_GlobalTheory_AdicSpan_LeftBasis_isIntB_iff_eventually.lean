-- Prove2me | Theorems.hex_a2.hex_ed.Thm_GlobalTheory_AdicSpan_LeftBasis_isIntB_iff_eventually
-- name    : GlobalTheory.AdicSpan.LeftBasis.isIntB_iff_eventually
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:11:37.729129+00:00
-- url     : https://prove2.me/theorems/a2ed79b3-096b-55c3-b662-3cf13c003106
-- title:
--   Left Basis: is Int B iff eventually
-- statement:
--   The Left Basis construction uses the is Int B iff eventually property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexBoxLatticesProduct.lean#L22-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexBoxLatticesProduct.lean#L22-L35

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntBTmulBasis
import Definitions.hex_c0.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyAdicIntegralSpanClosedMulStar
import Definitions.hex_fe.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexBoxLatticesProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount IsDedekindDomain GlobalTheory.AdicSpan
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.AdicSpan GlobalTheory.AdicSpan.LeftBasis

theorem GlobalTheory.AdicSpan.LeftBasis.isIntB_iff_eventually {M : Type} [Ring M] [Algebra ℚ M] {κ κ' : Type} [Fintype κ] [Fintype κ']
    (b : Module.Basis κ ℚ M) (b' : Module.Basis κ' ℚ M) :
    ∃ S : Finset (HeightOneSpectrum ℤ), ∀ v ∉ S, ∀ y, IsIntB v b y ↔ IsIntB v b' y := by sorry
