-- Prove2me | Theorems.hex_83.hex_56.Thm_GlobalTheory_T_placeComponent_pullback_latticeVector_mem_dual_span
-- name    : GlobalTheory.T.placeComponent_pullback_latticeVector_mem_dual_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:07:01.772433+00:00
-- url     : https://prove2.me/theorems/83560b54-a3e0-5748-bc8b-a1f4e139faf7
-- title:
--   T: place Component pullback lattice Vector mem dual span
-- statement:
--   The T construction uses the place Component pullback lattice Vector mem dual span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PlaceComponentPullbackLatticeVectorMemDualSpanStatement.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PlaceComponentPullbackLatticeVectorMemDualSpanStatement.lean#L10-L15

import Mathlib
import Definitions.hex_e6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlaceComponentPullbackLatticeVectorMemDualSpan
import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_05.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlaceComponentPullbackLatticeVectorMemDualSpanStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open Formalism.UG (bc prV)
open Matrix Formalism.UG Formalism.L2.PairingIndexBounds.F Formalism.L2.Forms Formalism.MainNotions.G.KAat
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.placeComponent_pullback_latticeVector_mem_dual_span : ∀ {D : D7} (i : ℕ) (hi : i ≤ D.R.m) {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 D.host.F))}
    (lev : StepLevel D.host.F D.host.E (sigD D) (gramN D i hi) T f bad) (x : UA D i hi) (v : HeightOneSpectrum (𝓞 D.host.F))
    (l : Fin (D.R.N i) → D.host.E), l ∈ latAd x.1 lev.Lb →
    (fun k => prV (E := D.host.E) v (pullV (F := D.host.F) x.1 l k)) ∈ latS (F := D.host.F) (v.adicCompletion D.host.F) (intV D.host.E v)
        (Submodule.span (𝓞 D.host.E) (dualSet (sigD D : D.host.E →+* D.host.E) (gramN D i hi) lev.Lb)) := by sorry
