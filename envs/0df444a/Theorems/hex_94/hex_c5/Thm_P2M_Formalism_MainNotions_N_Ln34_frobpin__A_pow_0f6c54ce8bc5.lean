-- Prove2me | Theorems.hex_94.hex_c5.Thm_P2M_Formalism_MainNotions_N_Ln34_frobpin__A_pow_0f6c54ce8bc5
-- name    : P2M_Formalism_MainNotions_N_Ln34_frobpin__A_pow_0f6c54ce8bc5
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:29:11.884527+00:00
-- url     : https://prove2.me/theorems/94c5d712-4dcd-5e8b-8152-76c696ea8bfd
-- title:
--   P2 M Formalism Main Notions N Ln34 frobpin  A pow 0f6c54ce8bc5: P2 M Formalism Main Notions N Ln34 frobpin  A pow 0f6c54ce8bc5
-- statement:
--   The P2 M Formalism Main Notions N Ln34 frobpin  A pow 0f6c54ce8bc5 construction uses the P2 M Formalism Main Notions N Ln34 frobpin  A pow 0f6c54ce8bc5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FrobPiNPf.lean#L116-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FrobPiNPf.lean#L116-L120

import Definitions.hex_4e.hex_75.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantUniformizer
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_37.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrobPiNPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)

theorem P2M_Formalism_MainNotions_N_Ln34_frobpin__A_pow_0f6c54ce8bc5 (I : Ideal (LetA O n)) (hφI : ∀ a ∈ I, W.φA a ∈ I) (k : ℕ) :
    ∀ a ∈ I ^ k, W.φA a ∈ I ^ k := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«frobpin_φA_pow» := P2M_Formalism_MainNotions_N_Ln34_frobpin__A_pow_0f6c54ce8bc5
