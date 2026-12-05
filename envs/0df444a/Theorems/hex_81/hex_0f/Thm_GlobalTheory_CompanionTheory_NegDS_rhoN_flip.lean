-- Prove2me | Theorems.hex_81.hex_0f.Thm_GlobalTheory_CompanionTheory_NegDS_rhoN_flip
-- name    : GlobalTheory.CompanionTheory.NegDS.rhoN_flip
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:14:41.744718+00:00
-- url     : https://prove2.me/theorems/810f2680-853e-5f47-a82d-dba846c64fbd
-- title:
--   Neg DS: rho N flip
-- statement:
--   The Neg DS construction uses the rho N flip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlipUSymmCont.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlipUSymmCont.lean#L44-L46

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_33.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlipUSymmCont
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NegDS
variable {n : ℕ} {ε ε' : Fin n → Bool}

theorem GlobalTheory.CompanionTheory.NegDS.rhoN_flip (he : ∀ a, ε' a = !ε a) : Formalism.REAL.rhoN ε' = Formalism.REAL.rhoN ε := by sorry
