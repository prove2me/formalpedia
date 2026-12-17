-- Prove2me | Theorems.hex_65.hex_d8.Thm_GlobalTheory_ConjExph_isConjMap_unique
-- name    : GlobalTheory.ConjExph.isConjMap_unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:07:51.55702+00:00
-- url     : https://prove2.me/theorems/65d82076-63b6-597e-ad60-43ada8573acc
-- title:
--   Conj Exph: is Conj Map unique
-- statement:
--   The Conj Exph construction uses the is Conj Map unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqConjugateOfIsConjMap.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqConjugateOfIsConjMap.lean#L24-L26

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

theorem GlobalTheory.ConjExph.isConjMap_unique (Y : Var F) {σ σ' : F →+* ℂ} {ι ι' : Pts Y σ' → Pts Y σ} (h : IsConjMap ι)
    (h' : IsConjMap ι') : ι = ι' := by sorry
