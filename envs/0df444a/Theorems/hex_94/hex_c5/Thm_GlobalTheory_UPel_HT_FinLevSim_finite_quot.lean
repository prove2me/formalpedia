-- Prove2me | Theorems.hex_94.hex_c5.Thm_GlobalTheory_UPel_HT_FinLevSim_finite_quot
-- name    : GlobalTheory.UPel.HT.FinLevSim.finite_quot
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T23:27:33.116008+00:00
-- url     : https://prove2.me/theorems/94c50e89-47dd-5058-a2d7-03433fbd4a2b
-- title:
--   Fin Lev Sim: finite quot
-- statement:
--   The Fin Lev Sim construction uses the finite quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLevelPairingEq.lean#L27-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLevelPairingEq.lean#L27-L38

import Mathlib
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGPull
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
import Definitions.hex_a8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjIdempotentModPrimePowStatement
import Definitions.hex_42.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearEquivOfAdjointSkewPairingsStatement
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelPairingEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.EtLev
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.FinLevSim

theorem GlobalTheory.UPel.HT.FinLevSim.finite_quot (O L : Type) [Ring O] [AddCommGroup L] [Module O L] [Module.Finite ℤ L] {N : ℕ}
    (hN : 0 < N) : Finite (L ⧸ mulSub O L N) := by sorry
