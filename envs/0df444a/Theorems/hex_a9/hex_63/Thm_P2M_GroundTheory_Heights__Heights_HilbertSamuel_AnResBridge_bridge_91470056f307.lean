-- Prove2me | Theorems.hex_a9.hex_63.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_bridge_91470056f307
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_bridge_91470056f307
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:15:00.157144+00:00
-- url     : https://prove2.me/theorems/a963765f-88e6-4150-83e4-466858c363a4
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge bridge 91470056f307: P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge bridge 91470056f307
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge bridge 91470056f307 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge bridge 91470056f307 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AnResBridge.lean#L103-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AnResBridge.lean#L103-L113

import Mathlib
import Definitions.hex_0f.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeA
import Definitions.hex_22.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgeSheet
import Definitions.hex_e9.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgeIntegrable
import Definitions.hex_fa.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgeNull
import Definitions.hex_f6.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel GroundTheory.Heights₂.Heights.HilbertSamuel.AnResBridge
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial MeasureTheory ReciprocityTheory.AnForm.M

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_bridge_91470056f307 {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P J : Ideal (MRing ι)} {e : ℕ}
    (R : AnRes P J e) (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ))
    (L : Fin e → HermLine ι) (A : HermLine ι) (s : MRing ι)
    (hP : IsArithVar P (e + 1)) (hΨ : IsGoodProj P Ψ) (hL : ∀ j, IsSmoothHerm (L j)) (hA : IsSmoothHerm A)
    (hs : IsSectionOn P A s) :
    ptsIntegralAt P Ψ (pot L) (logNorm A s) =
      mInt R.A (fun j => potOf R (L j)) (fun x => logNorm A s (R.lift x x)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AnResBridge».«bridge» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_bridge_91470056f307
