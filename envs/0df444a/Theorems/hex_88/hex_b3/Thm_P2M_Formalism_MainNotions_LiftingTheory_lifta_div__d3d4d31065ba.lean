-- Prove2me | Theorems.hex_88.hex_b3.Thm_P2M_Formalism_MainNotions_LiftingTheory_lifta_div__d3d4d31065ba
-- name    : P2M_Formalism_MainNotions_LiftingTheory_lifta_div__d3d4d31065ba
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:14:20.698241+00:00
-- url     : https://prove2.me/theorems/88b3bd31-1e9d-5409-bab3-4fb76af6673d
-- title:
--   P2 M Formalism Main Notions Lifting Theory lifta div  d3d4d31065ba: P2 M Formalism Main Notions Lifting Theory lifta div  d3d4d31065ba
-- statement:
--   The P2 M Formalism Main Notions Lifting Theory lifta div  d3d4d31065ba construction uses the P2 M Formalism Main Notions Lifting Theory lifta div  d3d4d31065ba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L1182-L1188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L1182-L1188

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] O]
attribute [local instance] liftb_modZ liftb_towZO liftb_towZA

theorem P2M_Formalism_MainNotions_LiftingTheory_lifta_div__d3d4d31065ba (W : LocWach PD LL O v n) (a t : LetA O n) (ha : a ∈ W.AΔ)
    (hU : IsUnit (algebraMap (LetA O n) W.EE a)) (hat : a * t ∈ W.AΔ) : t ∈ W.AΔ := by sorry

alias «Formalism».«MainNotions».«LiftingTheory».«lifta_divΔ» := P2M_Formalism_MainNotions_LiftingTheory_lifta_div__d3d4d31065ba
