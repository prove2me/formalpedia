-- Prove2me | Theorems.hex_5b.hex_e5.Thm_UpperTheory_N_invariants_length_admissible_of_nonzero_jumps
-- name    : UpperTheory.N.invariants_length_admissible_of_nonzero_jumps
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:26:50.782488+00:00
-- url     : https://prove2.me/theorems/5be58067-4f8c-5e6e-8f2e-3c35f77a1f9c
-- title:
--   N: invariants length admissible of nonzero jumps
-- statement:
--   The N construction uses the invariants length admissible of nonzero jumps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/InvariantsLengthAdmissibleOfNonzeroJumps.lean#L53-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/InvariantsLengthAdmissibleOfNonzeroJumps.lean#L53-L69

import Mathlib
import Definitions.hex_cd.hex_ab.Def_Development_AutomorphicArithmetic_ResidueCharacters_ExistsUnion
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted
import Definitions.hex_c9.hex_6d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocE
import Definitions.hex_5c.hex_45.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DecompositionInvariantsCondition
import Definitions.hex_81.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankLeOfSubsetClosureRange
import Definitions.hex_8e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenUnitInvariantsTwistedLatticeLeOfKillingExpone
import Definitions.hex_c1.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecompositionLocalAway
import Definitions.hex_fd.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousTwistedDualRhoO
import Definitions.hex_ec.hex_8a.Def_Development_AutomorphicArithmetic_ResidueCharacters_InvariantsLengthAdmissibleOfNonzeroJumps
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_26.hex_4d.Thm_GlobalTheory_NRows_LamUsed_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
open UpperTheory UpperTheory.N
variable {D : D7}
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

theorem UpperTheory.N.invariants_length_admissible_of_nonzero_jumps (i : D.nd.Loc) (N : ℕ) (hK : InvariantsKilledOverCyclotomic (D.loc (D.nd.l i))) (hC : CycAt N i)
    (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i) (dc : TruncatedSeriesCountingIdentities.Decl D i) (h : ℕ)
    (hρ : Continuous fun g => ((ρ π g : GL (Fin D.R.r) (D.nd.O i)) : Matrix (Fin D.R.r) (Fin D.R.r) (D.nd.O i)))
    (hM : JumpsNoZero i (T2O D.nd i ρ π) h) :
    EmbeddingTypes.H0ColumnLengthBound i ρ π dc (fun _ => c0L (D.nd.l i) N h (4 * D.R.n * D.R.nV)) := by sorry
