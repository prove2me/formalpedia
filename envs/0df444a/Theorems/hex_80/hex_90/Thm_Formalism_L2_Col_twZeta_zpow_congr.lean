-- Prove2me | Theorems.hex_80.hex_90.Thm_Formalism_L2_Col_twZeta_zpow_congr
-- name    : Formalism.L2.Col.twZeta_zpow_congr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T06:58:31.685786+00:00
-- url     : https://prove2.me/theorems/8090476e-1c6f-5fca-ac60-5fc262d85ff4
-- title:
--   Col: tw Zeta zpow congr
-- statement:
--   The Col construction uses the tw Zeta zpow congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwPsi.lean#L75-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwPsi.lean#L75-L90

import Definitions.hex_97.hex_e2.Def_Formalism_LocalToGlobal_Columns_ChainTwOk
import Definitions.hex_07.hex_42.Def_Formalism_LocalToGlobal_Columns_ChainTwPsi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {P : HeightOneSpectrum (𝓞 X.E)}
variable {σ₀ : X.K →+* ℂ} {xi0 : X.E} {D : ℕ}

theorem Formalism.L2.Col.twZeta_zpow_congr (hz : σ₀ (twZeta σ₀ (qOf P ^ D)) = Complex.exp (2 * Real.pi * Complex.I / ((qOf P ^ D : ℕ) : ℂ)))
    (hq : (qOf P).Prime) {b b' : ℤ} (h : ((qOf P : ℤ) ^ D) ∣ b - b') :
    twZeta σ₀ (qOf P ^ D) ^ b = twZeta σ₀ (qOf P ^ D) ^ b' := by sorry
