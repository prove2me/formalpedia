-- Prove2me | Theorems.hex_52.hex_be.Thm_P2M_GlobalTheory_ClosedFibre_mem_range_of_eval__cf39c2eda6ba
-- name    : P2M_GlobalTheory_ClosedFibre_mem_range_of_eval__cf39c2eda6ba
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:39:10.506158+00:00
-- url     : https://prove2.me/theorems/52be0d9a-ec46-5469-8d3b-9ef5233c0453
-- title:
--   P2 M Global Theory Closed Fibre mem range of eval  cf39c2eda6ba: P2 M Global Theory Closed Fibre mem range of eval  cf39c2eda6ba
-- statement:
--   The P2 M Global Theory Closed Fibre mem range of eval  cf39c2eda6ba construction uses the P2 M Global Theory Closed Fibre mem range of eval  cf39c2eda6ba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimeTensorPolynomialIsMaximalOfMemImage.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimeTensorPolynomialIsMaximalOfMemImage.lean#L11-L19

import Mathlib
import Definitions.hex_c7.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalMapMul
import Definitions.hex_53.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgClosedFractionRingOfMonicPolynomialsHaveRoo
import Definitions.hex_b5.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonicPolynomialsHaveRootsIffIntegrallyClosedAlgC
import Definitions.hex_ce.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeTensorPolynomialIsMaximalOfMemImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.EtC
open GlobalTheory GlobalTheory.ClosedFibre
open Polynomial
open scoped TensorProduct

theorem P2M_GlobalTheory_ClosedFibre_mem_range_of_eval__cf39c2eda6ba {K D : Type} [Field K] [IsAlgClosed K] [CommRing D] [IsDomain D]
    (ψ : K →+* D) (f : K[X]) (hf : f ≠ 0) (τ : D) (h : f.eval₂ ψ τ = 0) : ∃ r, ψ r = τ := by sorry

alias «GlobalTheory».«ClosedFibre».«mem_range_of_eval₂» := P2M_GlobalTheory_ClosedFibre_mem_range_of_eval__cf39c2eda6ba
