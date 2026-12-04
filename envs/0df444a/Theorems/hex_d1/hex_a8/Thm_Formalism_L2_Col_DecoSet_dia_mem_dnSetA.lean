-- Prove2me | Theorems.hex_d1.hex_a8.Thm_Formalism_L2_Col_DecoSet_dia_mem_dnSetA
-- name    : Formalism.L2.Col.DecoSet.dia_mem_dnSetA
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:26:31.350275+00:00
-- url     : https://prove2.me/theorems/d1a80f32-20f9-5b34-9775-21fe6cfc12a9
-- title:
--   Deco Set: dia mem dn Set A
-- statement:
--   The Deco Set construction uses the dia mem dn Set A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTLemmas.lean#L147-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTLemmas.lean#L147-L155

import Mathlib
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}

theorem Formalism.L2.Col.DecoSet.dia_mem_dnSetA (c : DiaG E ST) (P : ST) (q : 𝓞 E) (a : 𝓞 E ⧸ P.1.asIdeal)
    (d d' : DecoSet E n ST SG) : d'.dia c ∈ (d.dia c).dnSetA P q a ↔ d' ∈ d.dnSetA P q a := by sorry
