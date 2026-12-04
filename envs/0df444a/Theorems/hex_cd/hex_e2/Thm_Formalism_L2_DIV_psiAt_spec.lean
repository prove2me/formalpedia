-- Prove2me | Theorems.hex_cd.hex_e2.Thm_Formalism_L2_DIV_psiAt_spec
-- name    : Formalism.L2.DIV.psiAt_spec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:58:30.828402+00:00
-- url     : https://prove2.me/theorems/cde2aa32-8aee-53ac-a305-606066ab8045
-- title:
--   DIV: psi At spec
-- statement:
--   The DIV construction uses the psi At spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/PsiWeilOfAbsNorm.lean#L105-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/PsiWeilOfAbsNorm.lean#L105-L121

import Mathlib
import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_DivisionCompatibleToSub2Indef2
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9b.hex_b8.Def_Formalism_LocalToGlobal_Divisibility_PsiWeilOfAbsNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
variable (D : Formalism.BasicNotions.D7)

theorem Formalism.L2.DIV.psiAt_spec {Pg : Finset (Pl D.host.E)} (pl : (Σ k : Fin 2, D.nd.PlG k) ≃ ↥Pg)
    (res : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), kP (pl kv).1 ≃+* ZMod (D.host.g kv.1)) {ζ : Fin 2 → D.what₂.LL}
    (hζ : ∀ k, ζ k ^ D.host.g k = 1)
    (he : ∀ k, D.what₂.embLL (ζ k) = Complex.exp (2 * Real.pi * Complex.I / (D.host.g k : ℂ)))
    (kv : Σ k : Fin 2, D.nd.PlG k) (PP : Pl D.host.E) (e : (pl kv).1 = PP) (c : kP PP) (b : ℤ)
    (hb : xiBar D PP * c = (b : kP PP)) :
    D.what₂.embLL (psiAt D pl res ζ hζ kv PP e c) = Complex.exp (2 * Real.pi * Complex.I * b / (D.host.g kv.1 : ℂ)) := by sorry
