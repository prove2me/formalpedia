-- Prove2me | Theorems.hex_bc.hex_4d.Thm_GlobalTheory_CompanionTheory_DerWhit_twKer_derUnip_zero
-- name    : GlobalTheory.CompanionTheory.DerWhit.twKer_derUnip_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:38:10.795501+00:00
-- url     : https://prove2.me/theorems/bc4d246a-d4d8-5b0f-a068-d74746658f6b
-- title:
--   Der Whit: tw Ker der Unip zero
-- statement:
--   The Der Whit construction uses the tw Ker der Unip zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeZeroWhittakerKernel.lean#L38-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeZeroWhittakerKernel.lean#L38-L46

import Mathlib
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_3c.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeZeroWhittakerKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DerWhit

theorem GlobalTheory.CompanionTheory.DerWhit.twKer_derUnip_zero (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (ψ : AddChar k Circle) (N : ℕ) (V : Type) [AddCommGroup V]
    [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V) :
    twKer π (derUnip k N 0) (derChar k ψ N 0) = twKer π (unipB k (Fin N)) (whitChar ψ N) := by sorry
