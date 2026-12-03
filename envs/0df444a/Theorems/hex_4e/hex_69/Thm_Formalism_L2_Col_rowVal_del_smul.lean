-- Prove2me | Theorems.hex_4e.hex_69.Thm_Formalism_L2_Col_rowVal_del_smul
-- name    : Formalism.L2.Col.rowVal_del_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T08:54:49.417402+00:00
-- url     : https://prove2.me/theorems/4e6966a1-f7c6-5b4c-be4b-cbda2519b4c3
-- title:
--   Col: row Val del smul
-- statement:
--   The Col construction uses the row Val del smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefColLemmas.lean#L251-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefColLemmas.lean#L251-L254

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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R)

theorem Formalism.L2.Col.rowVal_del_smul {SG : Finset (HeightOneSpectrum (𝓞 X.E))}
    (a : UF X.E (R.N R.m - 1) × GLG X.E (R.N R.m - 1) SG) (d : DecoSet X.E (R.N R.m - 1) ∅ SG) :
    (rowVal W SG).Del (a • d) = ((rowVal W SG).Del d).map (((rowVal W SG).rho a.1).restrictScalars (𝓞 X.K)) := by sorry
