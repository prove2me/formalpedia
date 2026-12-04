-- Prove2me | Theorems.hex_89.hex_40.Thm_GlobalTheory_AdelMatLat_finite_not_integral
-- name    : GlobalTheory.AdelMatLat.finite_not_integral
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:32:00.9978+00:00
-- url     : https://prove2.me/theorems/8940c039-05cc-5376-98f8-a52af30d1af1
-- title:
--   Adel Mat Lat: finite not integral
-- statement:
--   The Adel Mat Lat construction uses the finite not integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeStableAlmostAllPlacesLeft.lean#L90-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeStableAlmostAllPlacesLeft.lean#L90-L92

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_e6.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeStableAlmostAllPlacesLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
noncomputable section
open scoped TensorProduct
open Matrix
open GlobalTheory GlobalTheory.AdelMatLat

theorem GlobalTheory.AdelMatLat.finite_not_integral {F : Type} [Field F] [NumberField F] (c : AF F) :
    {w : Pl F | evFin F w c ∉ w.adicCompletionIntegers F}.Finite := by sorry
