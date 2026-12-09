-- Prove2me | Theorems.hex_6d.hex_7c.Thm_Formalism_L2_Col_qdf_at_put_ne
-- name    : Formalism.L2.Col.qdf_at_put_ne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T00:05:50.250833+00:00
-- url     : https://prove2.me/theorems/6d7c4186-912b-53c1-ae1f-8d767cc18eec
-- title:
--   Col: qdf at put ne
-- statement:
--   The Col construction uses the qdf at put ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwQSurj.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwQSurj.lean#L43-L46

import Definitions.hex_e6.hex_f8.Def_Formalism_LocalToGlobal_Columns_TwQDefs
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_Columns_MtHeckeKv
import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Definitions.hex_41.hex_14.Def_Formalism_LocalToGlobal_Columns_TwQSurj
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
open Formalism.L2.DIV (Pl kP underPl St)
open Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable {hc : Formalism.BasicNotions.CMData F E} {n : ℕ} [NeZero n] {ST SG Q : Finset (Pl E)} {K : Type} [Field K] {Θ : LevQFam E K n Q}

theorem Formalism.L2.Col.qdf_at_put_ne (q : QLoc hc n Q Θ) (P : Q) (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (v : HeightOneSpectrum (𝓞 F))
    (hv : qv F P.1 ≠ v) (g : GL (Fin n) (E ⊗[F] v.adicCompletion F)) : q.at P (x * rll_put n v g) = q.at P x := by sorry
