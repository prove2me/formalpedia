-- Prove2me | Theorems.hex_9c.hex_dc.Thm_Formalism_MainNotions_N_Ln34_ClassMapPf_classMapPf_of
-- name    : Formalism.MainNotions.N.Ln34.ClassMapPf.classMapPf_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:55:00.020124+00:00
-- url     : https://prove2.me/theorems/9cdc0f36-869c-574e-9062-49033730822b
-- title:
--   Class Map Pf: class Map Pf of
-- statement:
--   The Class Map Pf construction uses the class Map Pf of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ClassMapPf.lean#L126-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ClassMapPf.lean#L126-L213

import Definitions.hex_c6.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionFree
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_37.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrobPiNPf
import Definitions.hex_7e.hex_17.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ClassMapPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.ClassMapPf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)

theorem Formalism.MainNotions.N.Ln34.ClassMapPf.classMapPf_of (π' : LetA O n) (E : ZMod n → Polynomial O) (e s' h' M : ℕ) (c : ZMod n)
    (hs1 : W.s = 1) (hp2 : PD.p ≠ 2) (hs' : 1 ≤ s') (hM : 1 ≤ M)
    (hp9 : Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations W e s' π' E) (hF : FrobPiN W T π' M)
    (h2a : Formalism.MainNotions.DeltaInvariantLattices.p2aK W T) (h2b : Formalism.MainNotions.DeltaInvariantLattices.p2b W T) (h7 : Formalism.MainNotions.DeltaInvariantLattices.p7 W T)
    (hres : Formalism.MainNotions.CrystallineLiftingBounds.coreResK W) :
    ClassMap W T π' (Formalism.MainNotions.DeltaInvariantLattices.Eat E π') h' M c := by sorry
