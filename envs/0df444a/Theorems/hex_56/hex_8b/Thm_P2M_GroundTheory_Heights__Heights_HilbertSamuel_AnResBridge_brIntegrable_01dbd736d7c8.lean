-- Prove2me | Theorems.hex_56.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_brIntegrable_01dbd736d7c8
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_brIntegrable_01dbd736d7c8
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:16:10.402818+00:00
-- url     : https://prove2.me/theorems/568b1801-8704-56b0-95dd-b8c81b5d4494
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge br Integrable 01dbd736d7c8: P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge br Integrable 01dbd736d7c8
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge br Integrable 01dbd736d7c8 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge br Integrable 01dbd736d7c8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AnResBridge.lean#L57-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AnResBridge.lean#L57-L61

import Mathlib
import Definitions.hex_0f.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeA
import Definitions.hex_22.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgeSheet
import Definitions.hex_e9.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgeIntegrable
import Definitions.hex_fa.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgeNull
import Definitions.hex_f6.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridge
import Theorems.hex_3f.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_brIntegrable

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
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {P J : Ideal (MRing ι)} {e : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_brIntegrable_01dbd736d7c8 (R : AnRes P J e) (L : Fin e → HermLine ι) (A : HermLine ι) (s : MRing ι)
    (hP : IsArithVar P (e + 1)) (hL : ∀ j, IsSmoothHerm (L j)) (hA : IsSmoothHerm A)
    (hs : IsSectionOn P A s) :
    MIntegrable R.A (fun j => potOf R (L j)) (fun x => logNorm A s (R.lift x x)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AnResBridge».«brIntegrable» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_brIntegrable_01dbd736d7c8
