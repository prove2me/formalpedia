-- Prove2me | Theorems.hex_a6.hex_1c.Thm_GlobalTheory_CompanionTheory_KerTwFin_finite_ratGL_mem
-- name    : GlobalTheory.CompanionTheory.KerTwFin.finite_ratGL_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T14:03:15.77555+00:00
-- url     : https://prove2.me/theorems/a61c7769-ddeb-53d0-afbd-777e676812e5
-- title:
--   Ker Tw Fin: finite rat GL mem
-- statement:
--   The Ker Tw Fin construction uses the finite rat GL mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteTwConjOfIsTest.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteTwConjOfIsTest.lean#L28-L34

import Mathlib
import Definitions.hex_6f.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_OnlyIsotropic
import Definitions.hex_0f.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotVanish
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_39.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteTwConjOfIsTest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Topology Set
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KerTwFin
variable {E : Type} [Field E] [NumberField E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.KerTwFin.finite_ratGL_mem {K : Set (GA E n)} (hK : IsCompact K) : {d : GL (Fin n) E | ratGL E n d ∈ K}.Finite := by sorry
