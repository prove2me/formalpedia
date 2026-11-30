-- Prove2me | Theorems.hex_b7.hex_46.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Patch_coords_rat
-- name    : GlobalTheory.CompanionTheory.Ar.SncBase.Patch.coords_rat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:59:52.977599+00:00
-- url     : https://prove2.me/theorems/b74657c2-220a-5a6d-ad05-d08a13570eda
-- title:
--   Patch: coords rat
-- statement:
--   The Patch construction uses the coords rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SncPatchAtEachComponent.lean#L125-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SncPatchAtEachComponent.lean#L125-L152

import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_34.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncChartOfSmoothCoords
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_77.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncPatchAtEachComponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase GlobalTheory.CompanionTheory.Ar.SncBase.Patch
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.SncBase.Patch.coords_rat {F R : Type} [Field F] [Algebra ℚ F] [Algebra.FormallyEtale ℚ F] [CommRing R]
    [Algebra F R] [Algebra ℚ R] [IsScalarTower ℚ F R] {e : ℕ} (z : Fin e → R)
    (h1 : LinearIndependent R fun i => KaehlerDifferential.D F R (z i))
    (h2 : Submodule.span R (Set.range fun i => KaehlerDifferential.D F R (z i)) = ⊤) :
    LinearIndependent R (fun i => KaehlerDifferential.D ℚ R (z i)) ∧
      Submodule.span R (Set.range fun i => KaehlerDifferential.D ℚ R (z i)) = ⊤ := by sorry
