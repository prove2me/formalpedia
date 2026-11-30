-- Prove2me | Theorems.hex_4e.hex_80.Thm_UpperTheory_V_Alg_hh_group
-- name    : UpperTheory.V.Alg.hh_group
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:10:25.565463+00:00
-- url     : https://prove2.me/theorems/4e80e867-ef16-5788-9cd0-32821f5da69b
-- title:
--   Alg: hh group
-- statement:
--   The Alg construction uses the hh group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/HhGroup.lean#L45-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/HhGroup.lean#L45-L132

import Definitions.hex_73.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_FramedTwoCoboundaries
import Definitions.hex_be.hex_08.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TripleNe
import Definitions.hex_c7.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_HhGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg

theorem UpperTheory.V.Alg.hh_group :
    ∀ (O : Type) [CommRing O] [IsLocalRing O] (ι X : Type) [Fintype ι] [DecidableEq ι] [AddCommGroup X] (w : ι → X) (Φ : FormData O w) (R : Type) [CommRing R] [Algebra O R] [IsCO O R],
      Φ.HH (1 : Matrix ι ι R) ∧ (∀ h h' : Matrix ι ι R, Φ.HH h → Φ.HH h' → Φ.HH (h * h')) ∧ (∀ h : Matrix ι ι R, Φ.HH h → ∃ h', Φ.HH h' ∧ h * h' = 1 ∧ h' * h = 1) ∧
      (∀ (R' : Type) [CommRing R'] [Algebra O R'] [IsCO O R'] (f : R →ₐ[O] R') (h : Matrix ι ι R), Φ.HH h → Φ.HH (h.map f)) ∧
      (∀ (Γ : Type) [Group Γ] (r0 : Γ →* Matrix ι ι O), Φ.Normalises r0 → ∀ (s : Γ) (h : Matrix ι ι R), Φ.HH h → Φ.HH ((r0 s).map (algebraMap O R) * h * (r0 s⁻¹).map (algebraMap O R))) ∧
      ∀ (t : Multiplicative X →* Rˣ) (h : Matrix ι ι R), Φ.HH h → Φ.HH (Matrix.of fun a b => (t (Multiplicative.ofAdd (w a - w b)) : R) * h a b) := by sorry
