-- Prove2me | Theorems.hex_5d.hex_9e.Thm_GlobalTheory_TupLevel_odd_absNorm
-- name    : GlobalTheory.TupLevel.odd_absNorm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:06:12.606003+00:00
-- url     : https://prove2.me/theorems/5d9eb08a-8eb7-53c6-b668-f49576845a17
-- title:
--   Tup Level: odd abs Norm
-- statement:
--   The Tup Level construction uses the odd abs Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TupleLevelPosOddBadPrimesPrimeToLevel.lean#L13-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TupleLevelPosOddBadPrimesPrimeToLevel.lean#L13-L32

import Mathlib
import Definitions.hex_95.hex_62.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_OffSmall
import Definitions.hex_dd.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PinColL
import Definitions.hex_3b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypePrimeBadPrimesLevelsHypothesesProof
import Definitions.hex_10.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TupleLevelPosOddBadPrimesPrimeToLevel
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.L2.Forms Formalism.L2.Ker
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.KJInf GlobalTheory.SeeSaw GlobalTheory.Fam GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TupLevel

theorem GlobalTheory.TupLevel.odd_absNorm {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E)) (h : (2 : 𝓞 E) ∉ P.asIdeal) :
    Odd (Ideal.absNorm P.asIdeal) := by sorry
