-- Prove2me | Theorems.hex_77.hex_29.Thm_GlobalTheory_AscFin_OneOrbitAt_fix_last
-- name    : GlobalTheory.AscFin.OneOrbitAt.fix_last
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:40:36.373781+00:00
-- url     : https://prove2.me/theorems/7729acbc-1915-5e4d-8505-d31eded9cc9b
-- title:
--   One Orbit At: fix last
-- statement:
--   The One Orbit At construction uses the fix last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SplitPlaceTuplesOneOrbitModUniformizerPower.lean#L79-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SplitPlaceTuplesOneOrbitModUniformizerPower.lean#L79-L101

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_80.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIntegralBasisCompletion
import Definitions.hex_d1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceMatrixEqOfAgreeWithFramedGL
import Definitions.hex_75.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousSplitPlaceHermitianFrameGLEmbedding
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_22.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsMaximalCompactUnnComponentStandardCartanIn
import Definitions.hex_a1.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceHermitianFrameProperties
import Definitions.hex_ab.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceTuplesOneOrbitModUniformizerPower
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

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
open ValuativeRel
open GlobalTheory GlobalTheory.AscFin GlobalTheory.AscFin.OneOrbitAt

theorem GlobalTheory.AscFin.OneOrbitAt.fix_last {k : Type} [CommRing k] {ρ : ℕ} (G U Uc : Matrix (Fin (ρ + 1)) (Fin (ρ + 1)) k)
    (hU : ∀ j, U (Fin.last ρ) j = if j = Fin.last ρ then 1 else 0)
    (hUc : ∀ j, Uc (Fin.last ρ) j = if j = Fin.last ρ then 1 else 0)
    (hG : ∀ q p, ¬ (p = Fin.last ρ ∧ q = Fin.last ρ) → G q p = 0) : Ucᵀ * G * U = G := by sorry
