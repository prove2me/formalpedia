-- Prove2me | Theorems.hex_d3.hex_b9.Thm_GlobalTheory_GroupBplus_Aff_Glue_agree_charts
-- name    : GlobalTheory.GroupBplus.Aff.Glue.agree_charts
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-17T22:56:41.146675+00:00
-- url     : https://prove2.me/theorems/d3b99bf5-e98b-5639-9cf6-48189b18f53c
-- title:
--   Glue: agree charts
-- statement:
--   The Glue construction uses the agree charts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionFunctionsGlue.lean#L34-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionFunctionsGlue.lean#L34-L74

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_de.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPrechartPointsSeparateStatement
import Definitions.hex_05.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFreeAffineOpenStatement
import Definitions.hex_f6.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfLocalCoveringStatement
import Definitions.hex_50.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingFromLocalizationsAwayStatement
import Definitions.hex_d4.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledMaximalCompactProductStatement
import Definitions.hex_68.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAlgHomLocalizationAwayVanishStatement
import Definitions.hex_c0.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFunctionsGlue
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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff GlobalTheory.GroupBplus.Aff.Glue

theorem GlobalTheory.GroupBplus.Aff.Glue.agree_charts {R K : Type} [CommRing R] [Field K] [Algebra R K] {G : Over (Sp R)} [GrpObj G]
    [IsCommMonObj G] {N : ℕ} {q q' : PrimeSpectrum R} (c : PreChart G N q) (c' : PreChart G N q')
    (hsep : ∀ x : c.C, (∀ ψ : c.C →ₐ[R] K, ψ x = 0) → x = 0) (g : Tors G N K → K) (a : c.C)
    (ha : ∀ ψ : c.C →ₐ[R] K, ψ a = g (torsMap ψ c.j)) (a' : c'.C)
    (ha' : ∀ ψ : c'.C →ₐ[R] K, ψ a' = g (torsMap ψ c'.j)) (D : Type) [CommRing D] [Algebra R D]
    (ψ : c.C →ₐ[R] D) (ψ' : c'.C →ₐ[R] D) (h : torsMap ψ c.j = torsMap ψ' c'.j) : ψ a = ψ' a' := by sorry
