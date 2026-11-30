-- Prove2me | Theorems.hex_6f.hex_c5.Thm_Formalism_MainNotions_ColumnSystems_Pf_single_cond
-- name    : Formalism.MainNotions.ColumnSystems.Pf.single_cond
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:13:14.364412+00:00
-- url     : https://prove2.me/theorems/6fc5a06f-4d66-5f83-9338-2d8c6523f15a
-- title:
--   Pf: single cond
-- statement:
--   The Pf construction uses the single cond property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CardEqChainSum.lean#L108-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CardEqChainSum.lean#L108-L155

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_9c.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CardEqChainSum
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
  {Lt : Letters (Fin N)} {B : Fin N → ℕ}

theorem Formalism.MainNotions.ColumnSystems.Pf.single_cond
    (hspan : Submodule.span O {G | ∃ P : PPath r N Lt B, ∃ I : ℤ → Finset (Fin r), IsSt P.mu I ∧ G = Psi O P.mu I} =
      Pol O r B)
    (hA3 : ∀ th M : Fin N → ℤ, Formalism.MainNotions.CovariantDegrees.A3at O N r Lt B th M) (Bd : ℤ)
    (hBd : ∀ (P : PPath r N Lt B) (I : ℤ → Finset (Fin r)), IsSt P.mu I → ∀ i a, -Bd ≤ P.mu i a ∧ P.mu i a ≤ Bd)
    (i : Fin N) (Mz : ℤ) (G : MvPolynomial (Fin N × Fin r) O) (hG : G ∈ Pol O r B) :
    lam1S Lt {j | j ≤ i} G ≤ ((Mz : ℤ) : WithBot ℤ) ↔
      G ∈ Submodule.span O ((fun x : TIdx r N Lt B => Psi O x.1.1.mu x.1.2) '' {x | x.1.1.mu i.succ 0 ≤ Mz}) := by sorry
