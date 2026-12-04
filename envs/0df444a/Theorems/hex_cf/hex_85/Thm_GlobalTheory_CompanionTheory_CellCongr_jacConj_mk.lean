-- Prove2me | Theorems.hex_cf.hex_85.Thm_GlobalTheory_CompanionTheory_CellCongr_jacConj_mk
-- name    : GlobalTheory.CompanionTheory.CellCongr.jacConj_mk
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:57:40.481434+00:00
-- url     : https://prove2.me/theorems/cf8598f3-584e-5ae4-8fdc-7641ac83ad88
-- title:
--   Cell Congr: jac Conj mk
-- statement:
--   The Cell Congr construction uses the jac Conj mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CellLeviTensorDecomposition.lean#L62-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CellLeviTensorDecomposition.lean#L62-L64

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_fe.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSphericalTwistOfJacquetConstituentEmptyBlock
import Definitions.hex_5e.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CellLeviTensorDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory.SmGL
open GroundTheory.Automorphic.Parabolic (levi parabolicInd jacquetRep JacquetModule sqrtModular leviIncl cellLeviSub normInducing unipotentRadical)
open GroundTheory.Automorphic.Iwasawa (blockUpper)
open GroundTheory.Automorphic (permGL indRep)
open DoubleCoset (doubleCoset)
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.EmptyFirstBlock
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellCongr
open Matrix
variable {F G V W : Type} [Field F] [Group G] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

theorem GlobalTheory.CompanionTheory.CellCongr.jacConj_mk (ρ : Representation F G V) {N N' : Subgroup G} (x : G)
    (hN : ∀ u ∈ N, x * u * x⁻¹ ∈ N') (hN' : ∀ u ∈ N', x⁻¹ * u * x⁻¹⁻¹ ∈ N) (v : V) :
    jacConj ρ x hN hN' (Submodule.Quotient.mk v) = Submodule.Quotient.mk (ρ x v) := by sorry
