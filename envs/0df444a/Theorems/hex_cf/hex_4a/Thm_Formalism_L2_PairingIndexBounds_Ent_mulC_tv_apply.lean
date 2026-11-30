-- Prove2me | Theorems.hex_cf.hex_4a.Thm_Formalism_L2_PairingIndexBounds_Ent_mulC_tv_apply
-- name    : Formalism.L2.PairingIndexBounds.Ent.mulC_tv_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:22:55.543275+00:00
-- url     : https://prove2.me/theorems/cf4a31f1-2467-5729-8f4e-e9118515ba7c
-- title:
--   Ent: mul C tv apply
-- statement:
--   The Ent construction uses the mul C tv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/WeylComplementDetCoeffSpan.lean#L576-L590
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/WeylComplementDetCoeffSpan.lean#L576-L590

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_3a.hex_e8.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_WeylComplementDetCoeffSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
variable {S : Type*} [CommRing S] {n : ℕ}

theorem Formalism.L2.PairingIndexBounds.Ent.mulC_tv_apply (i j : Fin n) (c : S) (x : Fin n → ℕ → S) (a : Fin n) (k : ℕ) :
    mulC (Matrix.transvection i j c) x a k = x a k + if a = i then c * x j k else 0 := by sorry
