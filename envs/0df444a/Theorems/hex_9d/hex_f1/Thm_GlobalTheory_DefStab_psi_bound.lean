-- Prove2me | Theorems.hex_9d.hex_f1.Thm_GlobalTheory_DefStab_psi_bound
-- name    : GlobalTheory.DefStab.psi_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:54:58.067234+00:00
-- url     : https://prove2.me/theorems/9df1bb8d-8aca-5c55-98ba-03255591d6ac
-- title:
--   Def Stab: psi bound
-- statement:
--   The Def Stab construction uses the psi bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DefiniteFormStabilizerFiniteAwayFromP.lean#L18-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DefiniteFormStabilizerFiniteAwayFromP.lean#L18-L62

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_ff.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPairValueLinear
import Definitions.hex_6b.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupTestFunctionSupportBoundedDenominators
import Definitions.hex_4c.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootFlatPushforwardGeoFun
import Definitions.hex_a9.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSumsVanishOfTrivialFlags
import Definitions.hex_62.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntOfDenLe
import Definitions.hex_fd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDenBdd
import Definitions.hex_cd.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteFormStabilizerFiniteAwayFromP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.DefStab
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.DefStab.psi_bound (G : HTGroup p) (B : GlobalTheory.LKDef.DForm G) : ∃ K : ℝ, ∀ y : GlobalTheory.LKCx.grp G B.β,
    ∀ (w : InfinitePlace G.F) (a b : Fin G.n), ‖G.psi w (((y : G.Cˣ × ℚˣ).1 : G.Cˣ) : G.C) a b‖ ≤
      K * Real.sqrt ((((y : G.Cˣ × ℚˣ).2 : ℚˣ) : ℚ) : ℝ) := by sorry
