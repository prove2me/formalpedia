-- Prove2me | Theorems.hex_ad.hex_37.Thm_Formalism_LFunctionChainParameters_HilbertSchmidtNormSquare_Kd_ram_sub
-- name    : Formalism.LFunctionChainParameters.HilbertSchmidtNormSquare.Kd_ram_sub
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T09:05:23.062856+00:00
-- url     : https://prove2.me/theorems/ad378388-8b48-443d-a5af-3de8cfb9ef2e
-- title:
--   Hilbert Schmidt Norm Square: Kd ram sub
-- statement:
--   The Hilbert Schmidt Norm Square construction uses the Kd ram sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SizeWindowBrackets/ChainSlopeWindows/TraceConjTransposeMulSelf.lean#L341-L347
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SizeWindowBrackets/ChainSlopeWindows/TraceConjTransposeMulSelf.lean#L341-L347

import Definitions.hex_45.hex_59.Def_Formalism_SizeWindowBrackets_TraceSquareAndDiagBounds
import Definitions.hex_de.hex_85.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_TraceConjTransposeMulSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.HilbertSchmidtNormSquare
noncomputable section
variable {ι : Type} [Fintype ι] {D : ℕ} {d r : ι → ℕ}

theorem Formalism.LFunctionChainParameters.HilbertSchmidtNormSquare.Kd_ram_sub (B : ∀ u, Matrix (Fin D) (Fin (d u)) ℂ) (V : ∀ u, Matrix (Fin (d u)) (Fin (r u)) ℂ)
    (ga : ι → ℝ) (hV : Isom V) (u : ι) :
    Kd (Bram B V) ga u - 1 = (V u)ᴴ * (Kd B ga u - 1) * V u := by sorry
