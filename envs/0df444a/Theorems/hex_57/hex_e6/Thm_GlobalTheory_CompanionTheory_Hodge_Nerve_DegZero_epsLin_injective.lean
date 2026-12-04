-- Prove2me | Theorems.hex_57.hex_e6.Thm_GlobalTheory_CompanionTheory_Hodge_Nerve_DegZero_epsLin_injective
-- name    : GlobalTheory.CompanionTheory.Hodge.Nerve.DegZero.epsLin_injective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:59:52.309028+00:00
-- url     : https://prove2.me/theorems/57e645d8-b2fd-5c59-a6fa-f1ded12fb6af
-- title:
--   Deg Zero: eps Lin injective
-- statement:
--   The Deg Zero construction uses the eps Lin injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NerveCechDegreeZeroCompatible.lean#L92-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NerveCechDegreeZeroCompatible.lean#L92-L101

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

theorem GlobalTheory.CompanionTheory.Hodge.Nerve.DegZero.epsLin_injective (he : Function.Surjective e) : Function.Injective (epsLin e G) := by sorry
