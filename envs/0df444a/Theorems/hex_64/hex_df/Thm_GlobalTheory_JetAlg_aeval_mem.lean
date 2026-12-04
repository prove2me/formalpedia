-- Prove2me | Theorems.hex_64.hex_df.Thm_GlobalTheory_JetAlg_aeval_mem
-- name    : GlobalTheory.JetAlg.aeval_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:09:42.753149+00:00
-- url     : https://prove2.me/theorems/64df0554-565e-5df4-8ef1-61845af3934c
-- title:
--   Jet Alg: aeval mem
-- statement:
--   The Jet Alg construction uses the aeval mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JetOperatorBideterminantBasisReprIsAlgebraic.lean#L35-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JetOperatorBideterminantBasisReprIsAlgebraic.lean#L35-L41

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_ed.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JetOperatorBideterminantBasisReprIsAlgebraic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Ker MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.JetAlg
open Formalism.L2.DIV Formalism.BasicNotions

theorem GlobalTheory.JetAlg.aeval_mem {σ τ : Type} {p : MvPolynomial σ ℂ} (hp : p ∈ algPol σ) (g : σ → MvPolynomial τ ℂ)
    (hg : ∀ v, g v ∈ algPol τ) : aeval g p ∈ algPol τ := by sorry
