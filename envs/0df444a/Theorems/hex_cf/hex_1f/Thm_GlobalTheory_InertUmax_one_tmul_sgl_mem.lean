-- Prove2me | Theorems.hex_cf.hex_1f.Thm_GlobalTheory_InertUmax_one_tmul_sgl_mem
-- name    : GlobalTheory.InertUmax.one_tmul_sgl_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:38:10.551806+00:00
-- url     : https://prove2.me/theorems/cf1f594d-92a0-559f-b112-84bbed9e72d2
-- title:
--   Inert Umax: one tmul sgl mem
-- statement:
--   The Inert Umax construction uses the one tmul sgl mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemMaxCompactOfTrivOutsideLocalIntegral.lean#L77-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemMaxCompactOfTrivOutsideLocalIntegral.lean#L77-L84

import Definitions.hex_5f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GEquivIntL
import Definitions.hex_a7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial Formalism.UG GlobalTheory.SatInd
noncomputable section
open TensorProduct
open GlobalTheory GlobalTheory.InertUmax
variable (L : Type) [Field L] [NumberField L] [IsCMField L]
omit [IsCMField L]

theorem GlobalTheory.InertUmax.one_tmul_sgl_mem (v : HeightOneSpectrum (𝓞 (maximalRealSubfield L)))
    (r : v.adicCompletion (maximalRealSubfield L))
    (hr : r ∈ v.adicCompletionIntegers (maximalRealSubfield L)) :
    ((1 : L) ⊗ₜ[maximalRealSubfield L] sgl L v r : AL L) ∈ ALint L := by sorry
