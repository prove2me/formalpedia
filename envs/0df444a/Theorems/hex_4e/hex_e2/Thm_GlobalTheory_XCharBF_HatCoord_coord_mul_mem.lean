-- Prove2me | Theorems.hex_4e.hex_e2.Thm_GlobalTheory_XCharBF_HatCoord_coord_mul_mem
-- name    : GlobalTheory.XCharBF.HatCoord.coord_mul_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T01:57:22.944476+00:00
-- url     : https://prove2.me/theorems/4ee2b0df-f7a3-59e4-8e55-0f2a0c6604dc
-- title:
--   Hat Coord: coord mul mem
-- statement:
--   The Hat Coord construction uses the coord mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CompletedDiagonalCoordinateMemCompletionConjAA.lean#L88-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CompletedDiagonalCoordinateMemCompletionConjAA.lean#L88-L110

import Mathlib
import Definitions.hex_d5.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TmulMemComplId
import Definitions.hex_38.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselVertexLatticeSplitsAlongWitt
import Definitions.hex_54.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompletedDiagonalCoordinateMemCompletionConjAA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory.XCharBF
noncomputable section
open GlobalTheory GlobalTheory.XCharBF GlobalTheory.XCharBF.HatCoord
open GlobalTheory.MonoBes
open scoped Pointwise
variable {D : D7}

theorem GlobalTheory.XCharBF.HatCoord.coord_mul_mem {A B B₀ A' B' B₀' : HSp D} {c c' ρ : ℕ} (a : HermitianOrthogonalExtensionData A B c (-1)) (d : HypDec B B₀ ρ)
    (hd : IsAuxiliaryVectorWittDec a d) (hc : 2 * ρ ≤ c) (a' : HermitianOrthogonalExtensionData A' B' c' (-1)) (d' : HypDec B' B₀' ρ) (hd' : IsAuxiliaryVectorWittDec a' d')
    (hc' : 2 * ρ ≤ c') (Λ : Lat A) (𝔟 : Fin c → FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) (Λ' : Lat A')
    (𝔟' : Fin c' → FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) {x : Matrix (Fin B'.rank) (Fin B.rank) D.host.E}
    (hx : x ∈ homLat (a.lat Λ 𝔟) (a'.lat Λ' 𝔟')) (p : Fin ρ) {b : D.host.E}
    (hb : b ∈ 𝔟 (Fin.castLE (by omega) p : Fin c).rev) :
    (d'.qY * x * d.e') p p * b ∈ 𝔟' (Fin.castLE (by omega) p : Fin c').rev := by sorry
