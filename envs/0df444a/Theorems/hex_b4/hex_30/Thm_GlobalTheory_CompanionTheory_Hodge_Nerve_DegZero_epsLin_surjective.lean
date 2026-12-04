-- Prove2me | Theorems.hex_b4.hex_30.Thm_GlobalTheory_CompanionTheory_Hodge_Nerve_DegZero_epsLin_surjective
-- name    : GlobalTheory.CompanionTheory.Hodge.Nerve.DegZero.epsLin_surjective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:54:41.89861+00:00
-- url     : https://prove2.me/theorems/b4308ad1-b20f-564f-a4fe-275ac04070e2
-- title:
--   Deg Zero: eps Lin surjective
-- statement:
--   The Deg Zero construction uses the eps Lin surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NerveCechDegreeZeroCompatible.lean#L111-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NerveCechDegreeZeroCompatible.lean#L111-L126

import Mathlib
import Definitions.hex_d3.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CubeResApply
import Definitions.hex_f1.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NerveCechDegreeZeroCompatible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.CompanionTheory.Hodge.Nerve
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge GlobalTheory.CompanionTheory.Hodge.Nerve GlobalTheory.CompanionTheory.Hodge.Nerve.DegZero
variable {R : Type} [CommRing R]
variable {P : Type} [SemilatticeInf P] {κ : Type} (e : κ → P) (G : Pᵒᵖ ⥤ ModuleCat.{0} R)

theorem GlobalTheory.CompanionTheory.Hodge.Nerve.DegZero.epsLin_surjective (he : Function.Injective e) (he' : Function.Surjective e) :
    Function.Surjective (epsLin e G) := by sorry
