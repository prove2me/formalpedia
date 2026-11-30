-- Prove2me | Theorems.hex_7d.hex_c2.Thm_Formalism_MainNotions_N_Ln34_ClassMapPf_classMapPf_local
-- name    : Formalism.MainNotions.N.Ln34.ClassMapPf.classMapPf_local
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:56:10.739166+00:00
-- url     : https://prove2.me/theorems/7dc223fc-3a68-5e23-b942-3e235d0466a3
-- title:
--   Class Map Pf: class Map Pf local
-- statement:
--   The Class Map Pf construction uses the class Map Pf local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ClassMapPf.lean#L50-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ClassMapPf.lean#L50-L102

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

theorem Formalism.MainNotions.N.Ln34.ClassMapPf.classMapPf_local (π' Eπ : LetA O n) (h' M : ℕ) (c : ZMod n)
    (hF : FrobPiN W T π' M)
    (hγ : ∀ x ∈ PiNS W T π' M, W.γD T W.gamK x ∈ PiNS W T π' M)
    (hker : ∀ w : ↥(W.wachCocyclesDelta T), (∃ m : W.DD T, Formalism.MainNotions.DeltaInvariantLattices.DInv W T m ∧
        (w : W.DD T × W.DD T) = (W.φD T m - m, W.γD T W.gamK m - m)) → W.clK T w = 0)
    (hf : ∀ pr : ↥(W.wachCocyclesDelta T), pr.1.1 ∈ InvS W T π' Eπ h' M c → pr.1.2 ∈ PiNS W T π' M →
        W.clK T pr ∈ latticeFiniteCohomology PD T.L) :
    ClassMap W T π' Eπ h' M c := by sorry
