-- Prove2me | Theorems.hex_c4.hex_f3.Thm_GlobalTheory_IndefiniteRowSideFullHecke_StandardDeterminantUnit_splitNonConj_vT
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.StandardDeterminantUnit.splitNonConj_vT
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:04:42.874262+00:00
-- url     : https://prove2.me/theorems/c4f3e3cb-fbf4-5d95-90d0-ee85deb44499
-- title:
--   Standard Determinant Unit: split Non Conj v T
-- statement:
--   The Standard Determinant Unit construction uses the split Non Conj v T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/StandardDeterminantUnit.lean#L55-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/StandardDeterminantUnit.lean#L55-L60

import Mathlib
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_d6.hex_73.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StandardDeterminantUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.StandardDeterminantUnit
open Formalism.L2.Col

theorem GlobalTheory.IndefiniteRowSideFullHecke.StandardDeterminantUnit.splitNonConj_vT {X : Fields} {Pr : Primes X} (hPr : Pr.Ok) (u : Pr.Word) : SplitNonConj (Pr.vT u) := by sorry
