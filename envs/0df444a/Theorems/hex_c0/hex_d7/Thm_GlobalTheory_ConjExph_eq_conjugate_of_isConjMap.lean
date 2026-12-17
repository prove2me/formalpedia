-- Prove2me | Theorems.hex_c0.hex_d7.Thm_GlobalTheory_ConjExph_eq_conjugate_of_isConjMap
-- name    : GlobalTheory.ConjExph.eq_conjugate_of_isConjMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:57:18.572347+00:00
-- url     : https://prove2.me/theorems/c0d7c648-c2f8-56f0-ba00-1790cada5d7f
-- title:
--   Conj Exph: eq conjugate of is Conj Map
-- statement:
--   The Conj Exph construction uses the eq conjugate of is Conj Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqConjugateOfIsConjMap.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqConjugateOfIsConjMap.lean#L15-L22

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_b5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryOfFrameNormConj
import Definitions.hex_2a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqConjugateOfIsConjMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.ChernReg
open scoped TensorProduct ContDiff
set_option autoImplicit false
open GlobalTheory GlobalTheory.ConjExph
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.ConjExph.eq_conjugate_of_isConjMap (Y : Var F) {σ σ' : F →+* ℂ} {ι : Pts Y σ' → Pts Y σ} (h : IsConjMap ι)
    (z : Pts Y σ') : σ = ComplexEmbedding.conjugate σ' := by sorry
