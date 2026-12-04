-- Prove2me | Theorems.hex_9e.hex_55.Thm_GlobalTheory_CompanionTheory_ModelS_FDer_fder
-- name    : GlobalTheory.CompanionTheory.ModelS.FDer.fder
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:23:43.747656+00:00
-- url     : https://prove2.me/theorems/9e55f4cb-6fb9-5757-8906-d1a2a332faf7
-- title:
--   FDer: fder
-- statement:
--   The FDer construction uses the fder property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InducedFunctionDerivativeAtOne.lean#L260-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InducedFunctionDerivativeAtOne.lean#L260-L273

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_ab.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionDerivativeAtOne
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat)
open GlobalTheory.CompanionTheory.GLK (e1 e2 f1)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModelS
open GlobalTheory.CompanionTheory.ModelS.FDer
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.ModelS.FDer.fder (n : ℕ) (lam : Fin n → ℤ) (_ : Antitone lam) (lev : Fin n → ℕ) (hl : IsLev lam lev) (F : SmF n)
    (hF : F.1 = fRaw lam lev) (a b : Fin n) (hle : lev b ≤ lev a) :
    (e1 DR a b F).1 1 = (if a = b then (lam a : ℂ) else 0) ∧
      (f1 DR a b F).1 1 = (if a = b then (yZ lam lev a : ℂ) else 0) := by sorry
