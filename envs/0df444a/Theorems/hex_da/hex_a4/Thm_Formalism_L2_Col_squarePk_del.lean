-- Prove2me | Theorems.hex_da.hex_a4.Thm_Formalism_L2_Col_squarePk_del
-- name    : Formalism.L2.Col.squarePk_del
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T08:53:49.068155+00:00
-- url     : https://prove2.me/theorems/daa45d07-e478-5c52-a23e-05926fd36887
-- title:
--   Col: square Pk del
-- statement:
--   The Col construction uses the square Pk del property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefColLemmas.lean#L215-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefColLemmas.lean#L215-L219

import Mathlib
import Definitions.hex_2b.hex_8a.Def_Formalism_LocalToGlobal_Columns_CoefCol
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable (X : Fields) {n : ℕ} (lam : X.Tau → DomWeight n) {D : Type} (L : D → Submodule (𝓞 X.E) (Sp X.E n))

theorem Formalism.L2.Col.squarePk_del {ga : UF X.E n} {d d' : D} (h : L d' = gmap ga.1 (L d)) :
    (squarePk X lam L).Del d' = ((squarePk X lam L).Del d).map (((squarePk X lam L).rho ga).restrictScalars (𝓞 X.K)) := by sorry
