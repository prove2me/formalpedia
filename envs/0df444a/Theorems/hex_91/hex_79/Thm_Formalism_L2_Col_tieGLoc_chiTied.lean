-- Prove2me | Theorems.hex_91.hex_79.Thm_Formalism_L2_Col_tieGLoc_chiTied
-- name    : Formalism.L2.Col.tieGLoc_chiTied
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:47:17.381868+00:00
-- url     : https://prove2.me/theorems/9179a5e4-a02d-57fa-9493-d25a3c4700f4
-- title:
--   Col: tie GLoc chi Tied
-- statement:
--   The Col construction uses the tie GLoc chi Tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlChi.lean#L93-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlChi.lean#L93-L107

import Definitions.hex_ff.hex_4d.Def_Formalism_LocalToGlobal_Columns_TiedGl
import Definitions.hex_b0.hex_50.Def_Formalism_LocalToGlobal_HermitianForms_DefsChi
import Definitions.hex_5a.hex_21.Def_Formalism_LocalToGlobal_Columns_TiedGlChi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.UG Formalism.L2.DIV
open Formalism.L2.Forms (kv)
variable {X : Fields} {Pr : Primes X} {hc : Formalism.BasicNotions.CMData X.F X.E} (hPr : Pr.Ok) (S : GSplit (Pr := Pr) hc) {m : ℕ}
  (Ch : Chars X Pr m) (σ₀ : X.K →+* ℂ) (hCh : Ch.Ok)

theorem Formalism.L2.Col.tieGLoc_chiTied : Formalism.L2.Forms.CharacterCompatible (tieGLoc hPr S Ch σ₀ hCh) m := by sorry
