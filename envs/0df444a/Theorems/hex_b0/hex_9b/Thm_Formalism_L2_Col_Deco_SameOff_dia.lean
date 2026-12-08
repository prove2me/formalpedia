-- Prove2me | Theorems.hex_b0.hex_9b.Thm_Formalism_L2_Col_Deco_SameOff_dia
-- name    : Formalism.L2.Col.Deco.SameOff.dia
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T06:43:05.559198+00:00
-- url     : https://prove2.me/theorems/b09b7513-3904-57ad-a8d0-1499b106c029
-- title:
--   Same Off: dia
-- statement:
--   The Same Off construction uses the dia property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedUpDnLoc.lean#L182-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedUpDnLoc.lean#L182-L189

import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_TiedLv
import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ}
variable [StarRing E]
variable [NeZero n] (ST SG : Finset (Pl E))

theorem Formalism.L2.Col.Deco.SameOff.dia {v : HeightOneSpectrum (𝓞 F)} {d d' : Deco E n ST SG} (h : Deco.SameOff ST SG v d d')
    (c : DiaG E ST) : Deco.SameOff ST SG v (d.dia c) (d'.dia c) := by sorry
