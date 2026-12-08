-- Prove2me | Theorems.hex_d4.hex_ac.Thm_GlobalTheory_TrueCx_PointWell_orbR_symm
-- name    : GlobalTheory.TrueCx.PointWell.orbR_symm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T00:44:15.934565+00:00
-- url     : https://prove2.me/theorems/d4ace127-50e6-5bf5-8286-58bba0ac0e4f
-- title:
--   Point Well: orb R symm
-- statement:
--   The Point Well construction uses the orb R symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PtEqOfPtOfFrameEq.lean#L35-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PtEqOfPtOfFrameEq.lean#L35-L43

import Mathlib
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_d7.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtEqOfPtOfFrameEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField MeasureTheory Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ENNReal
open GlobalTheory GlobalTheory.TrueCx GlobalTheory.TrueCx.PointWell
open Formalism.L2.PjFree ReciprocityTheory.ChartRestriction.G.Geo.Tor

theorem GlobalTheory.TrueCx.PointWell.orbR_symm {ι : Type} [Fintype ι] {p q : ℕ} {Γ : Subgroup (ι → GL (Fin p ⊕ Fin q) ℂ)} (hΓ : Γ ≤ UpqI ι p q)
    {z z' : DomI ι p q} (h : orbR Γ z z') : orbR Γ z' z := by sorry
