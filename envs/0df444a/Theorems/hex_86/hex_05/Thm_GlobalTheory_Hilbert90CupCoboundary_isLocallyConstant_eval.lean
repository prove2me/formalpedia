-- Prove2me | Theorems.hex_86.hex_05.Thm_GlobalTheory_Hilbert90CupCoboundary_isLocallyConstant_eval
-- name    : GlobalTheory.Hilbert90CupCoboundary.isLocallyConstant_eval
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:10:38.505412+00:00
-- url     : https://prove2.me/theorems/8605eeaa-68b8-482f-91e8-c339d566da62
-- title:
--   Hilbert90 Cup Coboundary: is Locally Constant eval
-- statement:
--   The Hilbert90 Cup Coboundary construction uses the is Locally Constant eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ZmodCocycleEqCoboundaryOfUnitTwistedCocycle.lean#L13-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ZmodCocycleEqCoboundaryOfUnitTwistedCocycle.lean#L13-L31

import Mathlib
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_d6.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerExponentOfGaloisElementIsKummerCharacterStatement
import Definitions.hex_cd.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Hilbert90LocallyConstantCocycleStatement
import Definitions.hex_d0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ZmodCocycleEqCoboundaryOfUnitTwistedCocycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NeedB Polynomial
noncomputable section
open IntermediateField
open GlobalTheory GlobalTheory.Hilbert90CupCoboundary

theorem GlobalTheory.Hilbert90CupCoboundary.isLocallyConstant_eval {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    (τ : Ω) : IsLocallyConstant (fun g : Ω ≃ₐ[K] Ω => g τ) := by sorry
