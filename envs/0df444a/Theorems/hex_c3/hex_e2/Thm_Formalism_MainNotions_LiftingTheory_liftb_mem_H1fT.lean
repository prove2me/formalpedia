-- Prove2me | Theorems.hex_c3.hex_e2.Thm_Formalism_MainNotions_LiftingTheory_liftb_mem_H1fT
-- name    : Formalism.MainNotions.LiftingTheory.liftb_mem_H1fT
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:14:31.817929+00:00
-- url     : https://prove2.me/theorems/c3e2f31e-3e14-55ec-97d9-e073be50165d
-- title:
--   Lifting Theory: liftb mem H1f T
-- statement:
--   The Lifting Theory construction uses the liftb mem H1f T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L87-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L87-L96

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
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

theorem Formalism.MainNotions.LiftingTheory.liftb_mem_H1fT (PD : PeriodData G Qp K₀ K B BdR) (T : LocLat G Qp LL O) (κ : LatticeCohomology T.L) :
    κ ∈ latticeFiniteCohomology PD T.L ↔ ∃ (c : G → T.V) (hc : c ∈ latticeCocycles T.L), c ∈ latticeFiniteCocycles PD T.L ∧
      (Submodule.Quotient.mk (⟨c, hc⟩ : ↥(latticeCocycles T.L)) : LatticeCohomology T.L) = κ := by sorry
