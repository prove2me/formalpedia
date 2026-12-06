-- Prove2me | Theorems.hex_b7.hex_3c.Thm_GlobalTheory_SmallFieldPieces_isHilbertCF_qb
-- name    : GlobalTheory.SmallFieldPieces.isHilbertCF_qb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T21:01:00.084227+00:00
-- url     : https://prove2.me/theorems/b73c66f3-37ba-5da9-84e2-594a5fdda16b
-- title:
--   Small Field Pieces: is Hilbert CF qb
-- statement:
--   The Small Field Pieces construction uses the is Hilbert CF qb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSmallFieldClassFieldPieces.lean#L97-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSmallFieldClassFieldPieces.lean#L97-L120

import Mathlib
import Definitions.hex_17.hex_45.Def_Formalism_LocalToGlobal_HilbertRowConditions_IsHilbertCF
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_02.hex_13.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscriminantRealSubfield
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_e2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqOfIsAlgebraic
import Definitions.hex_59.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NatCastMemDifferentIdeal
import Definitions.hex_86.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsRayFieldInRestrictScalars
import Definitions.hex_ab.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTorsionParamLattice
import Definitions.hex_7e.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvdDiscrTorsionField
import Definitions.hex_95.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiscFieldEqTorsionField
import Definitions.hex_21.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardFilterLeLogClassNumber
import Definitions.hex_0e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimeDvdOfMemDifferent
import Definitions.hex_21.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemConnectedComponentOfOneOfPos
import Definitions.hex_14.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSmallFieldClassFieldPieces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Host Formalism.L2.Rows GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Fld GlobalTheory.Mem.HD NumberField IsDedekindDomain
open GlobalTheory.HilbertInClosure
open scoped nonZeroDivisors IntermediateField
open GlobalTheory GlobalTheory.SmallFieldPieces

theorem GlobalTheory.SmallFieldPieces.isHilbertCF_qb (hA : GlobalArtinReciprocity) (hW : WeberRayFieldSt) (ι : Qb →+* ℂ) {d : ℕ}
    {F : IntermediateField ℚ ℂ} {A : WeierstrassCurve F} (hd : d.Prime) (h4 : d % 4 = 3) (h3 : 3 < d)
    (hF : IsGoodCMCurve d F A) :
    ∃ (_ : NumberField (hilbertField d F)) (_ : FiniteDimensional ℚ (qb ι (hilbertField d F))),
      IsHilbertCF d (qb ι (hilbertField d F)) := by sorry
