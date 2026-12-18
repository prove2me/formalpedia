-- Prove2me | Theorems.hex_87.hex_e2.Thm_GlobalTheory_T_exists_coboundary_of_pullback_nmul_coboundary
-- name    : GlobalTheory.T.exists_coboundary_of_pullback_nmul_coboundary
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T03:08:08.22327+00:00
-- url     : https://prove2.me/theorems/87e2f6b3-af5c-5d51-9fb5-2a11495607a0
-- title:
--   T: exists coboundary of pullback nmul coboundary
-- statement:
--   The T construction uses the exists coboundary of pullback nmul coboundary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoboundaryOfPullbackNmulCoboundaryStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoboundaryOfPullbackNmulCoboundaryStatement.lean#L7-L8

import Mathlib
import Definitions.hex_fd.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoboundaryOfPullbackNmulCoboundary
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_6d.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoboundaryOfPullbackNmulCoboundaryStatement
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_coboundary_of_pullback_nmul_coboundary : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] (d : ℕ) (G : PDivGroup p k) (c : Katz.Chart G d) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) k), c.IsLawOf μ → ∀ (κ : MvPowerSeries (Fin d ⊕ Fin d) k) (B : MvPowerSeries (Fin d) k), IsCoc μ κ → cob1 μ B = pull2 (nmul μ p) κ → c.ev 1 B = 0 → ∃ s, κ = cob1 μ s := by sorry
