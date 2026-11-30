-- Prove2me | Theorems.hex_9d.hex_42.Thm_Formalism_MainNotions_ColumnSystems_Pf_one_cond
-- name    : Formalism.MainNotions.ColumnSystems.Pf.one_cond
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:56:52.407657+00:00
-- url     : https://prove2.me/theorems/9d4207c6-b7d7-5299-9914-5a30c34dad98
-- title:
--   Pf: one cond
-- statement:
--   The Pf construction uses the one cond property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CardEqChainSum.lean#L260-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CardEqChainSum.lean#L260-L315

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_9c.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CardEqChainSum
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.PolBridge
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {N r : ℕ} [NeZero r]

theorem Formalism.MainNotions.ColumnSystems.Pf.one_cond [CharZero (KK O)] (D : Formalism.BasicNotions.D7) (LL : ChainLetters N)
    (hrange : Submodule.span O (Set.range (psiR (r := r) O LL)) = Pol O r LL.deg)
    (hspan : Submodule.span O {G | ∃ P : PPath r N (⟨LL.vec⟩ : Letters (Fin N)) LL.deg,
      ∃ I : ℤ → Finset (Fin r), IsSt P.mu I ∧ G = Psi O P.mu I} = Pol O r LL.deg)
    (hA3 : ∀ th M : Fin N → ℤ, Formalism.MainNotions.CovariantDegrees.A3at O N r (⟨LL.vec⟩ : Letters (Fin N)) LL.deg th M) (Bd : ℤ)
    (hBd : ∀ (P : PPath r N (⟨LL.vec⟩ : Letters (Fin N)) LL.deg) (I : ℤ → Finset (Fin r)), IsSt P.mu I →
      ∀ i a, -Bd ≤ P.mu i a ∧ P.mu i a ≤ Bd)
    {q : ℕ} (J : Fin q → ℕ) (M : Fin q → WithTop ℤ) (hJ : ∀ k, J k ≤ N)
    (k : Fin q) (G : MvPolynomial (Fin N × Fin r) O) (hG : G ∈ Pol O r LL.deg) :
    MvPolynomial.map (algebraMap O (KK O)) G ∈ YCond (KK O) (r := r) LL (J k) (M k) ↔
      G ∈ Submodule.span O (psiR O LL '' sK LL J M k) := by sorry
