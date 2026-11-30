-- Prove2me | Theorems.hex_b0.hex_f7.Thm_GlobalTheory_TateTop_exists_pow_smul_mem
-- name    : GlobalTheory.TateTop.exists_pow_smul_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T05:08:02.726064+00:00
-- url     : https://prove2.me/theorems/b0f77906-9a48-410c-8cfb-4cadf913c19f
-- title:
--   Tate Top: exists pow smul mem
-- statement:
--   The Tate Top construction uses the exists pow smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/H2EquivOfTorsionCharacter.lean#L425-L439
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/H2EquivOfTorsionCharacter.lean#L425-L439

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.Cyc.TwistLift
open Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.TateTop
variable {l : ℕ} [Fact l.Prime] {LL : Type} [Field LL] [Algebra ℚ_[l] LL] [TopologicalSpace LL]
  {O : Type} [CommRing O] [Algebra O LL]

theorem GlobalTheory.TateTop.exists_pow_smul_mem (hO : GoodO (Qp := ℚ_[l]) LL O) :
    ∀ x : LL, ∃ n : ℕ, ∀ a : ℤ_[l], algebraMap ℚ_[l] LL ((l : ℚ_[l]) ^ n * a) * x ∈
      Set.range (algebraMap O LL) := by sorry
