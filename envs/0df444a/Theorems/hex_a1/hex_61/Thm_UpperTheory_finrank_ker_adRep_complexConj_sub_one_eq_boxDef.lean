-- Prove2me | Theorems.hex_a1.hex_61.Thm_UpperTheory_finrank_ker_adRep_complexConj_sub_one_eq_boxDef
-- name    : UpperTheory.finrank_ker_adRep_complexConj_sub_one_eq_boxDef
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:45:14.719333+00:00
-- url     : https://prove2.me/theorems/a16135b1-bb33-5554-b9a2-f56fa50b93e9
-- title:
--   Upper Theory: finrank ker ad Rep complex Conj sub one eq box Def
-- statement:
--   The Upper Theory construction uses the finrank ker ad Rep complex Conj sub one eq box Def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/FinrankKerAdRepComplexConjSubOneEqBoxDef.lean#L94-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/FinrankKerAdRepComplexConjSubOneEqBoxDef.lean#L94-L144

import Definitions.hex_79.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_BoxDefs
import Definitions.hex_1c.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_FinrankKerAdRepComplexConjSubOneEqBoxDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.U3 UpperTheory.V.Alg
open UpperTheory.V.U3.FixDim

theorem UpperTheory.finrank_ker_adRep_complexConj_sub_one_eq_boxDef :
    ∀ (O k : Type) [CommRing O] [Field k] [Algebra O k], (2 : k) ≠ 0 → ∀ {Γ : Type} [Group Γ] (η : Γ →* ℤˣ) (Ψ : Γ →* kˣ) (c : Γ), η c = -1 → Ψ c = 1 → ∀ j : ℤ,
          Module.finrank k (LinearMap.ker (FormData.adRep (blockPairingForm_normalises_baseLift O η Ψ) j c - 1)) = boxDef j := by sorry
