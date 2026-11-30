-- Prove2me | Theorems.hex_81.hex_88.Thm_GlobalTheory_ZJ_GenericWt_exists_universal
-- name    : GlobalTheory.ZJ.GenericWt.exists_universal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:33:10.393384+00:00
-- url     : https://prove2.me/theorems/8188128e-3fda-592b-b635-04496c495745
-- title:
--   Generic Wt: exists universal
-- statement:
--   The Generic Wt construction uses the exists universal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TorusStableWeightsGenericFibre.lean#L153-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TorusStableWeightsGenericFibre.lean#L153-L182

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_c5.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfTorusBased
import Definitions.hex_63.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsScalMulEqZero
import Definitions.hex_f9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PullPullAndSplitPull
import Definitions.hex_1b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusCutByInvariantRatiosField
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_2b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusStableWeightsGenericFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ GlobalTheory.ZJ.SplitPull
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.GenericWt

theorem GlobalTheory.ZJ.GenericWt.exists_universal {R : Type} [CommRing R] [IsNoetherianRing R] {G : Over (Sp R)} [GrpObj G]
    [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] (C : Charts G.left) (a a' : {i // C.wt i = C.c₀})
    (he : ⊤ ≤ eSec G ⁻¹ᵁ C.W a) :
    ∃ (Z : Over (Sp R)) (k₀ g₀ : Z ⟶ G), LocallyOfFiniteType Z.hom ∧ QuasiCompact Z.hom ∧ C.InK a k₀ ∧
      ⊤ ≤ g₀.left ⁻¹ᵁ C.W a' ∧ ∀ (Y : Over (Sp R)) (k g : Y ⟶ G), C.InK a k → ⊤ ≤ g.left ⁻¹ᵁ C.W a' →
        ∃ φ : Y ⟶ Z, k = φ ≫ k₀ ∧ g = φ ≫ g₀ := by sorry
