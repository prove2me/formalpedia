-- Prove2me | Theorems.hex_67.hex_33.Thm_Formalism_L2_Col_rll_single_inclV
-- name    : Formalism.L2.Col.rll_single_inclV
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:55:37.595564+00:00
-- url     : https://prove2.me/theorems/673380a0-527a-5a16-9ba7-884f1846678e
-- title:
--   Col: rll single incl V
-- statement:
--   The Col construction uses the rll single incl V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelLocT.lean#L151-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelLocT.lean#L151-L156

import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Definitions.hex_68.hex_7f.Def_Formalism_LocalToGlobal_Columns_RecLevelLocT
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
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
open Formalism.UG Formalism.UG.P
variable {E : Type} [Field E] [NumberField E] (n : ℕ) [NeZero n]
variable {F : Type} [Field F] [NumberField F] [Algebra F E]

theorem Formalism.L2.Col.rll_single_inclV (v : HeightOneSpectrum (𝓞 F)) (i : Fin n) (e : E) :
    (fun j => inclE (F := F) (v.adicCompletion F) ((Pi.single i e : Fin n → E) j)) =
      Pi.single i (inclE (F := F) (v.adicCompletion F) e) := by sorry
