-- Prove2me | Theorems.hex_5b.hex_70.Thm_Formalism_L2_Col_map_MfL
-- name    : Formalism.L2.Col.map_MfL
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:26:21.067139+00:00
-- url     : https://prove2.me/theorems/5b70b675-bbd2-5a3f-b954-9d5f1e5abb3b
-- title:
--   Col: map Mf L
-- statement:
--   The Col construction uses the map Mf L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColFormsLemmas.lean#L176-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColFormsLemmas.lean#L176-L181

import Mathlib
import Definitions.hex_a0.hex_5e.Def_Formalism_LocalToGlobal_Columns_ColForms
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)

theorem Formalism.L2.Col.map_MfL (hX : X.Ok) (hPr : Pr.Ok) (hbig : 2 * X.f * R.k < Pr.g 0 - 1) (u : Pr.Word)
    (s : (colGSD W Ch u 0).Sec) :
    (MfL W Ch u).map (((colGSD W Ch u 0).resFree (colOk W Ch hX u 0) s (colFree W Ch hX hPr hbig u) :
      (colGSD W Ch u 0).EqFun →ₗ[X.K] ((colGSD W Ch u 0).Cl → (colGSD W Ch u 0).V)).restrictScalars (𝓞 X.K)) =
      Submodule.pi Set.univ fun c => (colGSD W Ch u 0).Del (s.rep c) := by sorry
