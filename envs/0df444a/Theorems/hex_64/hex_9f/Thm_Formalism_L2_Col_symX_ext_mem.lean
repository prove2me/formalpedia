-- Prove2me | Theorems.hex_64.hex_9f.Thm_Formalism_L2_Col_symX_ext_mem
-- name    : Formalism.L2.Col.symX_ext_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T00:18:00.678502+00:00
-- url     : https://prove2.me/theorems/649fc8fd-2ed0-5cbc-bfa0-4107d7e16e86
-- title:
--   Col: sym X ext mem
-- statement:
--   The Col construction uses the sym X ext mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSymExt.lean#L63-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSymExt.lean#L63-L70

import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Definitions.hex_78.hex_93.Def_Formalism_LocalToGlobal_Columns_Record
import Definitions.hex_7c.hex_3a.Def_Formalism_LocalToGlobal_Columns_RecLevelSymExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions (Ranks)
variable {κ : Type} [CommRing κ]

theorem Formalism.L2.Col.symX_ext_mem {E : Type} [Field E] [NumberField E] [StarRing E] {SG : Finset (HeightOneSpectrum (𝓞 E))} {N n : ℕ}
    (hN : N = n + 1) (k r t m rS : ℕ) (hn : n = r + m * t) (hr : r ≤ n) (hrN : r ≤ N) (g : GLG E n SG) (w : SG)
    (hg : g w ∈ HJsym (𝓞 E ⧸ w.1.asIdeal) n k r t m rS hr) :
    extGH hN g w ∈ HXmsym (𝓞 E ⧸ w.1.asIdeal) N k r t m rS hrN := by sorry
