-- Prove2me | Theorems.hex_7f.hex_a3.Thm_GlobalTheory_T_nonempty_localised_forms_type_section_hecke
-- name    : GlobalTheory.T.nonempty_localised_forms_type_section_hecke
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:38:53.792702+00:00
-- url     : https://prove2.me/theorems/7fa32ab4-dd18-578c-9629-6ff8163ad332
-- title:
--   T: nonempty localised forms type section hecke
-- statement:
--   The T construction uses the nonempty localised forms type section hecke property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyLocalisedFormsTypeSectionHeckeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyLocalisedFormsTypeSectionHeckeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_9c.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyLocalisedFormsTypeSectionHecke
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyLocalisedFormsTypeSectionHeckeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.L2 NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial GlobalTheory.Pass GlobalTheory.PendOf
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.nonempty_localised_forms_type_section_hecke : ∀ (D : D7) (M : MtFam D) (i : D.nd.Loc), HeckeTied D M → HeckeRational D M → AVTied D M → GlobalTheory.EtaJoin.SplitUnif D → GlobalTheory.EtaJoin.HeckeScalar M i → Nonempty (Sec D i) := by sorry
