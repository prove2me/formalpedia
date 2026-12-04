-- Prove2me | Theorems.hex_b9.hex_6d.Thm_Formalism_L2_Col_glk_prod_i
-- name    : Formalism.L2.Col.glk_prod_i
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:57:21.880902+00:00
-- url     : https://prove2.me/theorems/b96d6194-a38b-511a-919c-94b3c4176840
-- title:
--   Col: glk prod i
-- statement:
--   The Col construction uses the glk prod i property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGl.lean#L28-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGl.lean#L28-L53

import Definitions.hex_e8.hex_3f.Def_Formalism_LocalToGlobal_Columns_TiedGlPl
import Definitions.hex_fd.hex_55.Def_Formalism_LocalToGlobal_Columns_TiedGlLev
import Definitions.hex_ff.hex_4d.Def_Formalism_LocalToGlobal_Columns_TiedGl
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
open Formalism.UG Formalism.UG.P Formalism.L2.DIV
open Formalism.L2.Forms (kv redM InJ)
variable {X : Fields} {Pr : Primes X} (hc : Formalism.BasicNotions.CMData X.F X.E) (hPr : Pr.Ok)
open Classical

theorem Formalism.L2.Col.glk_prod_i (A : Pr.vGs → ℂ) (i : Fin 2) :
    ∏ w ∈ Pr.vG i, (if h : w ∈ Pr.vGs then A ⟨w, h⟩ else 1) =
      ∏ᶠ (v : HeightOneSpectrum (𝓞 X.F)) (h : (Pr.g i : 𝓞 X.F) ∈ v.asIdeal), A (gwOf hc hPr i v h) := by sorry
