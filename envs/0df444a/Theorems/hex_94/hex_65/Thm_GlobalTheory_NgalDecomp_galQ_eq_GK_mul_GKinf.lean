-- Prove2me | Theorems.hex_94.hex_65.Thm_GlobalTheory_NgalDecomp_galQ_eq_GK_mul_GKinf
-- name    : GlobalTheory.NgalDecomp.galQ_eq_GK_mul_GKinf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:21:44.541408+00:00
-- url     : https://prove2.me/theorems/9465262d-b3df-56f4-bce6-29967ff28d62
-- title:
--   Ngal Decomp: gal Q eq GK mul GKinf
-- statement:
--   The Ngal Decomp construction uses the gal Q eq GK mul GKinf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisQlEqGaloisKPrimeMulGaloisKinfty.lean#L16-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisQlEqGaloisKPrimeMulGaloisKinfty.lean#L16-L63

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_b3.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPowRamifiedUniformizerFieldZpowStatement
import Definitions.hex_f4.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormMinpolyCoeffZeroPowOfPowEqNegStatement
import Definitions.hex_b5.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LeAdjoinCompatibleRootsOfFiniteKummerTowerStatement
import Definitions.hex_2e.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankMulMinpolyNatDegreeLeOfPowEqNegStatement
import Definitions.hex_94.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisDecompOfDisjointStatement
import Definitions.hex_08.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisQlEqGaloisKPrimeMulGaloisKinfty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
open GlobalTheory GlobalTheory.NgalDecomp

theorem GlobalTheory.NgalDecomp.galQ_eq_GK_mul_GKinf : ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (ϖ : PiSys l e), e + 1 = l ^ a → ∀ g : GQ l, ∃ h ∈ GK (ϖ.field a), ∃ k ∈ ϖ.GKinf, g = h * k := by sorry
