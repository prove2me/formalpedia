-- Prove2me | Theorems.hex_a7.hex_61.Thm_Formalism_L2_Col_diaG_eq_dia
-- name    : Formalism.L2.Col.diaG_eq_dia
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:26:14.14098+00:00
-- url     : https://prove2.me/theorems/a761e46b-64a0-5e42-9fad-3b0c794cde7f
-- title:
--   Col: dia G eq dia
-- statement:
--   The Col construction uses the dia G eq dia property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTLemmas.lean#L231-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTLemmas.lean#L231-L234

import Mathlib
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Theorems.hex_e6.hex_79.Thm_Formalism_L2_Col_DecoSet_dia_smul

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

theorem Formalism.L2.Col.diaG_eq_dia (c : DiaG X.E ST) :
    haveI : SMulCommClass (DiaG X.E ST) (formGSD C Λ).G (formGSD C Λ).D :=
      ⟨fun c a d => DecoSet.dia_smul c (FormG.incl Λ a) d⟩
    diaG C Λ c = (GSD.Slice.dia (formGSD C Λ) c).op := by sorry
