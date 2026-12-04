-- Prove2me | Theorems.hex_9c.hex_51.Thm_GlobalTheory_CompanionTheory_KFin_LeviPt_sigR_inclR
-- name    : GlobalTheory.CompanionTheory.KFin.LeviPt.sigR_inclR
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:27:52.995097+00:00
-- url     : https://prove2.me/theorems/9c5172ea-484c-5464-9dd9-401df4ac37fb
-- title:
--   Levi Pt: sig R incl R
-- statement:
--   The Levi Pt construction uses the sig R incl R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BlockTriangularMemMinimalParabolic.lean#L246-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BlockTriangularMemMinimalParabolic.lean#L246-L248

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

theorem GlobalTheory.CompanionTheory.KFin.LeviPt.sigR_inclR {F E : Type} [Field F] [Field E] [Algebra F E] (A : Type) [CommRing A] [Algebra F A]
    (σ : E →ₐ[F] E) (e : E) : sigR A σ (inclR A e) = inclR A (σ e) := by sorry
