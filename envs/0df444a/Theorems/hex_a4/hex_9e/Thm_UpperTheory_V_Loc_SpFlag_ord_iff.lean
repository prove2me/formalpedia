-- Prove2me | Theorems.hex_a4.hex_9e.Thm_UpperTheory_V_Loc_SpFlag_ord_iff
-- name    : UpperTheory.V.Loc.SpFlag.ord_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:55:45.18379+00:00
-- url     : https://prove2.me/theorems/a49e8cf2-fb8b-53bb-b4aa-a598370e2fef
-- title:
--   Sp Flag: ord iff
-- statement:
--   The Sp Flag construction uses the ord iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/SpFlag.lean#L308-L402
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/SpFlag.lean#L308-L402

import Definitions.hex_bc.hex_12.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsFirstOrderDeformationOfRZero
import Definitions.hex_01.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_SpFlag
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.HV UpperTheory.V.Base IsLocalRing
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.SpFlag
open Polynomial
variable {R E : Type} [CommRing R] [CommRing E]

theorem UpperTheory.V.Loc.SpFlag.ord_iff {H : Type} [Group H] (π : R →+* E) (hπ : ∀ a, π a = 1 → IsUnit a) (I : Subgroup H) (ps : Fin 4 → H → R)
    {s₀ : H} (hs : s₀ ∈ I) (r : H →* M4 R) {ν : R}
    (hd : ∀ i j, i ≠ j → IsUnit (ps i s₀ - ps j s₀)) (hu : ∀ i, IsUnit (ps i s₀)) (hν : ∀ i, ps i.rev s₀ * ps i s₀ = ν)
    (hX : IsGSp ν (r s₀)) (hred : (r s₀).map π = Matrix.diagonal fun a => π (ps a s₀)) :
    Ord I ps s₀ r ↔ ∃ (h : (M4 R)ˣ) (κ : Fin 4 → H →* Rˣ), IsGSp 1 (h : M4 R) ∧ (h : M4 R).map π = 1 ∧ FlagIn r h κ ∧
      ∀ i, ∀ s ∈ I, (κ i s : R) = ps i s := by sorry
