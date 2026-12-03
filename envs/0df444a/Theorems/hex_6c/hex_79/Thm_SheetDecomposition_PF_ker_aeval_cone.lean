-- Prove2me | Theorems.hex_6c.hex_79.Thm_SheetDecomposition_PF_ker_aeval_cone
-- name    : SheetDecomposition.PF.ker_aeval_cone
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T23:02:37.211975+00:00
-- url     : https://prove2.me/theorems/6c796438-acc6-5e40-b4e8-92bf5e3ba644
-- title:
--   PF: ker aeval cone
-- statement:
--   The PF construction uses the ker aeval cone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushPFc.lean#L61-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushPFc.lean#L61-L81

import Definitions.hex_9a.hex_64.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushPFa
import Definitions.hex_bf.hex_8e.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushPFb
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_53.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ImageCoord
import Definitions.hex_2e.hex_82.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushPFc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition SheetDecomposition.PF
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal intNum pointConeMap)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ b, Fintype (ι b)] {K' : Type} [Fintype K'] {ι' : K' → Type}
  [∀ b, Fintype (ι' b)]
variable {Ω₁ : Type} [Field Ω₁] {Ω : Type} [Field Ω] [Algebra Ω₁ Ω]

theorem SheetDecomposition.PF.ker_aeval_cone {Φ : Type} [Field Φ] (y : (Σ b, ι b) → Ω) (ν : MvPolynomial K Ω →+* Φ) (hν : Function.Injective ν) :
    RingHom.ker (aeval (fun p : Σ b, ι b => ν (C (y p) * X p.1)) : MRing ι →ₐ[ℤ] Φ) = mCoordIdeal y := by sorry
