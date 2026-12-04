-- Prove2me | Theorems.hex_4c.hex_6b.Thm_GlobalTheory_GramJacobi_jacobi_minor
-- name    : GlobalTheory.GramJacobi.jacobi_minor
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:42:58.657592+00:00
-- url     : https://prove2.me/theorems/4c6b5d9d-6b78-5401-a310-93f8479d5af1
-- title:
--   Gram Jacobi: jacobi minor
-- statement:
--   The Gram Jacobi construction uses the jacobi minor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetEqOfColsUnit.lean#L30-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetEqOfColsUnit.lean#L30-L66

import Mathlib
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_fd.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetEqOfColsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta MeasureTheory GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.Chamber GlobalTheory.AdelicU GlobalTheory.TruncKer GlobalTheory.Orb
open Finset
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GramJacobi

theorem GlobalTheory.GramJacobi.jacobi_minor {n R : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (G H : Matrix n n R) (hHG : H * G = 1) (p : n → Prop) [DecidablePred p] :
    (H.toSquareBlockProp fun i => ¬ p i).det * G.det = (G.toSquareBlockProp p).det := by sorry
