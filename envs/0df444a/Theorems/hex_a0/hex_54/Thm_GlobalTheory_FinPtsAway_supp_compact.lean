-- Prove2me | Theorems.hex_a0.hex_54.Thm_GlobalTheory_FinPtsAway_supp_compact
-- name    : GlobalTheory.FinPtsAway.supp_compact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T02:57:59.095693+00:00
-- url     : https://prove2.me/theorems/a0541e01-7c0e-52c3-a56b-ff6288fe9f7f
-- title:
--   Fin Pts Away: supp compact
-- statement:
--   The Fin Pts Away construction uses the supp compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BtOrderEqTopOfEtale.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BtOrderEqTopOfEtale.lean#L12-L20

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_81.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousCharpolyCoeffMulLeftFiniteAdelesAwayPStatement
import Definitions.hex_88.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactFiniteAdelesAwayPBoundedDenominatorsStatement
import Definitions.hex_2e.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimePowMulRatEqIntOfIntegralAwayStatement
import Definitions.hex_ca.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BtOrderEqTopOfEtale
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.FinPtsAway

theorem GlobalTheory.FinPtsAway.supp_compact (p : ℕ) [Fact p.Prime] (G : HTGroup p) (L : G.Level) (f : G.GAf → ℂ)
    (hf : IsTest (MonoidHom.id _) L.K.toSubgroup L.K.toSubgroup f) :
    ∃ Q : Set G.GAf, IsCompact Q ∧ ∀ g, f g ≠ 0 → g ∈ Q := by sorry
