-- Prove2me | Theorems.hex_8f.hex_07.Thm_GlobalTheory_HeightCounting_HeckeLat_hL_goodL
-- name    : GlobalTheory.HeightCounting.HeckeLat.hL_goodL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:36:15.08531+00:00
-- url     : https://prove2.me/theorems/8f078259-1a8b-5ee2-943f-6dfc13f92d11
-- title:
--   Hecke Lat: h L good L
-- statement:
--   The Hecke Lat construction uses the h L good L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeStableRationalLattice.lean#L309-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeStableRationalLattice.lean#L309-L317

import Mathlib
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_1c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCentralGroupAlgebraIdempotentUniversal
import Definitions.hex_75.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedLatticeFinitelyGeneratedSpanning
import Definitions.hex_c9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTwistSideFormsLeSpanGoodLiftForms
import Definitions.hex_e5.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeInIsotypicSup
import Definitions.hex_26.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeStableRationalLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.HeckeLat

theorem GlobalTheory.HeightCounting.HeckeLat.hL_goodL (D : D7) (S : RatDat D.ntw) (In : RatIn D S) (j k : ℕ) (P : PlE D.host) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m)
    (hkP : 1 ≤ k ∧ k ≤ D.R.r ∧ IsSplitPl D.host P ∧ P ∉ In.Sb) (y : S.WL j) (hy : y ∈ goodL D S In.θ j) :
    In.hL j k P y ∈ goodL D S In.θ j := by sorry
