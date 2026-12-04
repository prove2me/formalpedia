-- Prove2me | Theorems.hex_99.hex_f8.Thm_GlobalTheory_T_exists_splitTorus_kernel_genericFibre
-- name    : GlobalTheory.T.exists_splitTorus_kernel_genericFibre
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:33:21.976806+00:00
-- url     : https://prove2.me/theorems/99f81f29-c5a2-5281-b13a-03ed6cca36d4
-- title:
--   T: exists split Torus kernel generic Fibre
-- statement:
--   The T construction uses the exists split Torus kernel generic Fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsSplitTorusKernelGenericFibreStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsSplitTorusKernelGenericFibreStatement.lean#L12-L13

import Mathlib
import Definitions.hex_b8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSplitTorusKernelGenericFibre
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_c5.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfTorusBased
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3f.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSplitTorusKernelGenericFibreStatement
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
open GlobalTheory.ZJ
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_splitTorus_kernel_genericFibre : ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G] [Smooth G.hom] [IsSeparated G.hom] [QuasiCompact G.hom] (C : Charts G.left) (d : ℕ) (c : Fin d → C.Cl) (Sg : Set (Sp R)) [IsAffineHom (pullback.fst G.hom (Out.jK R))], Dense Sg → C.SplitOn c Sg → ∀ (a) (j : Fin d → C.I), C.Based c a j → ∃ i : splitTorus (Sp (FractionRing R)) (Fin d → ℤ) ⟶ ((Over.pullback (Out.jK R)).obj G), Charts.KerIs (H := ((Over.pullback (Out.jK R)).obj G)) (C.pull (pullback.fst G.hom (Out.jK R))) a j i := by sorry
