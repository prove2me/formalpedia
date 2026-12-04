-- Prove2me | Theorems.hex_5b.hex_9e.Thm_GlobalTheory_CompanionTheory_KFin_LeviPt_cT_add
-- name    : GlobalTheory.CompanionTheory.KFin.LeviPt.cT_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:29:25.119311+00:00
-- url     : https://prove2.me/theorems/5b9ecdba-0091-5fb0-8444-8a68d43ee795
-- title:
--   Levi Pt: c T add
-- statement:
--   The Levi Pt construction uses the c T add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BlockTriangularMemMinimalParabolic.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BlockTriangularMemMinimalParabolic.lean#L15-L16

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_21.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockTriangularMemMinimalParabolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.KFin
open Formalism.UG (cT)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin GlobalTheory.CompanionTheory.KFin.LeviPt
variable {K : Type} [CommRing K] (c : K →+* K)

theorem GlobalTheory.CompanionTheory.KFin.LeviPt.cT_add {m p : Type} (M N : Matrix m p K) : cT c (M + N) = cT c M + cT c N := by sorry
