-- Prove2me | Theorems.hex_79.hex_12.Thm_Formalism_MainNotions_DIV_Proofs_ScaledLatticeNorms_fcoord_smul
-- name    : Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms.fcoord_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:38:00.85089+00:00
-- url     : https://prove2.me/theorems/7912e873-480f-5e99-a6c4-b060bf638c62
-- title:
--   Scaled Lattice Norms: fcoord smul
-- statement:
--   The Scaled Lattice Norms construction uses the fcoord smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/FamilyStatementOfScaledLemmas.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/FamilyStatementOfScaledLemmas.lean#L16-L22

import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_4e.hex_2e.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_ClosedPartStatementHolds
import Definitions.hex_03.hex_d0.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_FamilyStatementOfScaledLemmas
import Theorems.hex_2d.hex_c4.Thm_Formalism_HN_HeightGram_fcoord_smul
import Theorems.hex_e3.hex_a5.Thm_Formalism_HN_PlaceDecomposition_fcoord_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
variable {K : Type} [Field K] [NumberField K] [StarRing K]
  {V ι : Type} [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]

theorem Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms.fcoord_smul (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ) (v : InfinitePlace K)
    (k : K) (x : V) :
    Formalism.HermitianLatticesTheory.fcoord b X v (k • x) = v.embedding k • Formalism.HermitianLatticesTheory.fcoord b X v x := by sorry
