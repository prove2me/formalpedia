-- Prove2me | Theorems.hex_be.hex_1b.Thm_GlobalTheory_NL_RightExactKs_mem_GKs_iff
-- name    : GlobalTheory.NL.RightExactKs.mem_GKs_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:21:19.24506+00:00
-- url     : https://prove2.me/theorems/be1b06d4-cfd0-57f1-82bb-c98d3a07600c
-- title:
--   Right Exact Ks: mem GKs iff
-- statement:
--   The Right Exact Ks construction uses the mem GKs iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemContinuousCocyclesRestrictLattice.lean#L158-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemContinuousCocyclesRestrictLattice.lean#L158-L162

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_bc.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoboundaryMemBlochKatoCocycles
import Definitions.hex_1b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrystallineCyclotomicLevelOfFinrankInvariants
import Definitions.hex_cf.hex_74.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_WeakIdealLattices
import Definitions.hex_35.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictCrystallineDeRhamFiniteExt
import Definitions.hex_5b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoRightExactStatement
import Definitions.hex_67.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemContinuousCocyclesRestrictLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.RightExactKs
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N TensorProduct GlobalTheory.NL
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.NL.RightExactKs.mem_GKs_iff (P : LocPrime l) {K LL : FinExt l} {s m : ℕ}
    (W : LocWach (P.PD K) ↥LL.1 ↥(OL LL) (P.v LL) m) (hs : W.s = s) (x : ↥(GK K)) :
    x ∈ W.GKs ↔ (x : GQ l) ∈ GK (GlobalTheory.IndefiniteRowSideFullHecke.LevelConstants.KsFin K s) := by sorry
