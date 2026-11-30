-- Prove2me | Theorems.hex_51.hex_a9.Thm_P2M_GlobalTheory_T_lattice_divisible_coboundaries_le_locConst_cocycles__2d81799b3cac
-- name    : P2M_GlobalTheory_T_lattice_divisible_coboundaries_le_locConst_cocycles__2d81799b3cac
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:14:42.725666+00:00
-- url     : https://prove2.me/theorems/51a9b55e-25bc-55ff-81aa-a793b501617b
-- title:
--   P2 M Global Theory T lattice divisible coboundaries le loc Const cocycles  2d81799b3cac: P2 M Global Theory T lattice divisible coboundaries le loc Const cocycles  2d81799b3cac
-- statement:
--   The P2 M Global Theory T lattice divisible coboundaries le loc Const cocycles  2d81799b3cac construction uses the P2 M Global Theory T lattice divisible coboundaries le loc Const cocycles  2d81799b3cac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LatticeDivisibleCoboundariesLeLocConstCocyclesAlStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LatticeDivisibleCoboundariesLeLocConstCocyclesAlStatement.lean#L13-L14

import Mathlib
import Definitions.hex_1c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeDivisibleCoboundariesLeLocConstCocyclesAl
import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_55.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IoLMk
import Definitions.hex_4d.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeDivisibleCoboundariesLeLocConstCocyclesAlStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_lattice_divisible_coboundaries_le_locConst_cocycles__2d81799b3cac : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (K : FinExt l) (LL : Type) [Field LL] [Algebra ℚ_[l] LL] [TopologicalSpace LL] (O : Type) [CommRing O] [Algebra O LL], GoodO (Qp := ℚ_[l]) LL O → ∀ (A : GRep ↥(GK K) ℚ_[l] LL O) (LA : Lattice (O := O) A.ρ), BD LA ≤ divisibleCocycles LA := by sorry

alias «GlobalTheory».«T».«lattice_divisible_coboundaries_le_locConst_cocycles'» := P2M_GlobalTheory_T_lattice_divisible_coboundaries_le_locConst_cocycles__2d81799b3cac
