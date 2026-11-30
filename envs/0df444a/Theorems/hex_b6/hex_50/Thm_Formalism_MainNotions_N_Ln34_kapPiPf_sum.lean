-- Prove2me | Theorems.hex_b6.hex_50.Thm_Formalism_MainNotions_N_Ln34_kapPiPf_sum
-- name    : Formalism.MainNotions.N.Ln34.kapPiPf_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:30:48.167243+00:00
-- url     : https://prove2.me/theorems/b6509411-0c8d-51c2-998a-f31fa9f2398a
-- title:
--   Ln34: kap Pi Pf sum
-- statement:
--   The Ln34 construction uses the kap Pi Pf sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/KapPiPf.lean#L60-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/KapPiPf.lean#L60-L102

import Definitions.hex_2e.hex_ab.Def_Formalism_SharpRestriction_LevelLetterCocycles_FirstFrameStepImplication
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_bc.hex_6d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_SumIocPadicValNatAddFactorial
import Definitions.hex_a9.hex_29.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_KapPiPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules

theorem Formalism.MainNotions.N.Ln34.kapPiPf_sum {ι : Type*} [Fintype ι] (p : ℕ) [Fact p.Prime] (up : ι → Bool) (b : ι → ℕ)
    (S h' : ℕ) (hb : ∀ τ, 0 < b τ) (hbh : ∀ τ, b τ + S ≤ h') (Ω : Finset ℤ)
    (hΩ : ∀ i ∈ Ω, ∃ τ, (up τ = true ∧ -((b τ : ℤ) + S) ≤ i ∧ i < -(b τ : ℤ)) ∨
      (up τ = false ∧ (b τ : ℤ) ≤ i ∧ i < b τ + S)) :
    ∑ i ∈ Ω, (1 + padicValNat p i.natAbs) ≤
      Fintype.card ι * (S + padicValNat p S.factorial + Nat.log p h') := by sorry
