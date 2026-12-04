-- Prove2me | Theorems.hex_a7.hex_b3.Thm_Formalism_L2_Col_diamond_single_eq
-- name    : Formalism.L2.Col.diamond_single_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:26:20.863958+00:00
-- url     : https://prove2.me/theorems/a7b3a021-1d80-52c4-8420-dceb920ca23b
-- title:
--   Col: diamond single eq
-- statement:
--   The Col construction uses the diamond single eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTLemmas.lean#L182-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTLemmas.lean#L182-L182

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
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
  (C : CoefPk X n (DecoSet X.E n ST SG)) (Λ : LevFam X.E X.K n SG)
open Classical

theorem Formalism.L2.Col.diamond_single_eq (P : ST) (c : (𝓞 X.E ⧸ P.1.asIdeal)ˣ) : diamondOperatorOnForms' C Λ P c = diaG C Λ (Pi.mulSingle P c) := by sorry
