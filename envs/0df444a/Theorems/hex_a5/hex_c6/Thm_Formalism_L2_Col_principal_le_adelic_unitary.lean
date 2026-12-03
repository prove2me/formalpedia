-- Prove2me | Theorems.hex_a5.hex_c6.Thm_Formalism_L2_Col_principal_le_adelic_unitary
-- name    : Formalism.L2.Col.principal_le_adelic_unitary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T05:36:19.830087+00:00
-- url     : https://prove2.me/theorems/a5c6e97c-4448-56b4-bc38-84e8ee3a3ba3
-- title:
--   Col: principal le adelic unitary
-- statement:
--   The Col construction uses the principal le adelic unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/Adelic.lean#L166-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/Adelic.lean#L166-L167

import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_f9.hex_1c.Def_Formalism_LocalToGlobal_Columns_Adelic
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
open Formalism.L2.DIV (Pl kP St redAt redFn princAt resS intGL frGL)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ)
variable [NeZero n] (ST SG : Finset (Pl E))

theorem Formalism.L2.Col.principal_le_adelic_unitary : K1 hc n ST SG ≤ UAd hc n := by sorry
