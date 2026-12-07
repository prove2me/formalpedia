-- Prove2me | Theorems.hex_4f.hex_ed.Thm_PositivityTheory_LocInh_tiedA_grMap_mem
-- name    : PositivityTheory.LocInh.tiedA_grMap_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:31:25.572197+00:00
-- url     : https://prove2.me/theorems/4fed18d7-5ba6-583c-890d-1d76e8ff2af6
-- title:
--   Loc Inh: tied A gr Map mem
-- statement:
--   The Loc Inh construction uses the tied A gr Map mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/TiedAInvOfTheta.lean#L52-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/TiedAInvOfTheta.lean#L52-L59

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_8b.hex_2e.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_NonemptyThetaLOfTied
import Definitions.hex_cc.hex_fa.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FilQuot
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
import Definitions.hex_b2.hex_7f.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_TiedAInvOfTheta
import Theorems.hex_ea.hex_86.Thm_GroundTheory_PAdicHodge_maximalIdeal_eq_span_tBdR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct
open scoped Formalism.Per6
open GroundTheory.PAdicHodge
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} {AI : LocAinf l P}
variable (K : IntermediateField ℚ_[l] (PadicAlgCl l))

theorem PositivityTheory.LocInh.tiedA_grMap_mem {i : ℤ} (x : IsPerfectoidField.fil ℂ_[l] l i)
    (hx : ∀ σ : Gal(PadicAlgCl l/K),
      σ • (x : Per6.BdR l) - x ∈ IsPerfectoidField.fil ℂ_[l] l (i + 1)) :
    IsPerfectoidField.grMap maximalIdeal_eq_span_tBdR i x ∈ (cpTwistRep K i).invariants := by sorry
