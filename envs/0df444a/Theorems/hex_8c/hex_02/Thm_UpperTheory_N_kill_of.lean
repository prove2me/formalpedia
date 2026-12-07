-- Prove2me | Theorems.hex_8c.hex_02.Thm_UpperTheory_N_kill_of
-- name    : UpperTheory.N.kill_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:26:44.494325+00:00
-- url     : https://prove2.me/theorems/8c026163-4a6c-52a4-a0cf-85e85a5f0254
-- title:
--   N: kill of
-- statement:
--   The N construction uses the kill of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/InvariantsLengthAdmissibleOfNonzeroJumps.lean#L30-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/InvariantsLengthAdmissibleOfNonzeroJumps.lean#L30-L48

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

theorem UpperTheory.N.kill_of (i : D.nd.Loc) (N : ℕ) (hK : InvariantsKilledOverCyclotomic (D.loc (D.nd.l i))) (hC : CycAt N i)
    (M : GE D.nd →* Matrix (Fin D.R.r) (Fin D.R.r) (D.nd.O i)) (h : ℕ) (hM : JumpsNoZero i M h)
    (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i)) (C : TruncatedSeriesCountingIdentities.CoefExt D i w hw)
    (hc : ∀ v, Continuous fun g => matRep (TruncatedSeriesCountingIdentities.locC C M) g v)
    (L2 : Lattice (O := ↥(OL C.LL)) (matRep (TruncatedSeriesCountingIdentities.locC C M))) :
    ∀ x : (Fin D.R.r → ↥C.LL.1) ⧸ L2.T, (∀ g, actD L2 g x = x) →
      ((D.nd.l i : ↥(OL C.LL)) ^ c0L (D.nd.l i) N h (4 * D.R.n * D.R.nV)) • x = 0 := by sorry
