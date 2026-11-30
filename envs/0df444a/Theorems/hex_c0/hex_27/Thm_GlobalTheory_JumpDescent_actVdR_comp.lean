-- Prove2me | Theorems.hex_c0.hex_27.Thm_GlobalTheory_JumpDescent_actVdR_comp
-- name    : GlobalTheory.JumpDescent.actVdR_comp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T17:45:22.645231+00:00
-- url     : https://prove2.me/theorems/c02718c9-af66-57ea-b17a-2657f87cd00d
-- title:
--   Jump Descent: act Vd R comp
-- statement:
--   The Jump Descent construction uses the act Vd R comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DeRhamJumpDescent.lean#L133-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DeRhamJumpDescent.lean#L133-L140

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6d.hex_12.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerWindowSums
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_b3.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeRhamJumpDescent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JumpDescent
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N TensorProduct
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
variable {LL : Type} [Field LL] [Algebra ℚ_[l] LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V]

theorem GlobalTheory.JumpDescent.actVdR_comp {K K' : FinExt l} (h : K.1 ≤ K'.1) (ρ : Representation LL ↥(GK K) V)
    (g : ↥(GK K')) (x : V ⊗[ℚ_[l]] P.R.BdR) :
    actVdR (P.PD K') (ρ.comp (Subgroup.inclusion (GK_le h))) g x =
      actVdR (P.PD K) ρ (Subgroup.inclusion (GK_le h) g) x := by sorry
