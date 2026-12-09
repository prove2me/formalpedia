-- Prove2me | Theorems.hex_91.hex_b3.Thm_Formalism_L2_Col_twPsiQ_exists
-- name    : Formalism.L2.Col.twPsiQ_exists
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T07:01:12.264207+00:00
-- url     : https://prove2.me/theorems/91b3ca68-f207-5347-a20c-985df6c3d36e
-- title:
--   Col: tw Psi Q exists
-- statement:
--   The Col construction uses the tw Psi Q exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwPsi.lean#L111-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwPsi.lean#L111-L119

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

theorem Formalism.L2.Col.twPsiQ_exists (hq : (qOf P).Prime) (hu : ((qOf P : ℕ) : 𝓞 X.E) ∉ P.asIdeal ^ 2) (hxi : IntAt P xi0) {a : X.E}
    (ha : IntAt P ((qOf P : X.E) ^ D * a)) : ∃ b : ℤ, IntAt P (xi0 * a - (b : X.E) / (qOf P : X.E) ^ D) := by sorry
