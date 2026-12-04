-- Prove2me | Theorems.hex_92.hex_60.Thm_GlobalTheory_GaussModulus_locK_congr
-- name    : GlobalTheory.GaussModulus.locK_congr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:26:01.68112+00:00
-- url     : https://prove2.me/theorems/926015bf-5354-5018-a819-bfd635ce2a32
-- title:
--   Gauss Modulus: loc K congr
-- statement:
--   The Gauss Modulus construction uses the loc K congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocKCongr.lean#L56-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocKCongr.lean#L56-L69

import Mathlib
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_ae.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocKCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.HeckeEps
open Formalism.L2.Host (atFin unif IsUnitAt)
open GlobalTheory GlobalTheory.GaussModulus
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.GaussModulus.locK_congr {χ : HChar E} {w : HeightOneSpectrum (𝓞 E)} {a : ℕ} (hχ : LevelLe χ w a) {y y' : Eˣ}
    (hy : w.valuation E (y : E) = 1) (hy' : w.valuation E (y' : E) = 1)
    (hd : w.valuation E ((y : E) - y') ≤ WithZero.exp (-(a : ℤ))) : χ.locK w y = χ.locK w y' := by sorry
