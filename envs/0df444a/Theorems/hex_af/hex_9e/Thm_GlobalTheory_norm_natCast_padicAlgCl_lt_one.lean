-- Prove2me | Theorems.hex_af.hex_9e.Thm_GlobalTheory_norm_natCast_padicAlgCl_lt_one
-- name    : GlobalTheory.norm_natCast_padicAlgCl_lt_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:37:19.150131+00:00
-- url     : https://prove2.me/theorems/af9e9339-1070-5b7d-9c8c-1b8d317886a6
-- title:
--   Global Theory: norm nat Cast padic Alg Cl lt one
-- statement:
--   The Global Theory construction uses the norm nat Cast padic Alg Cl lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisRepWeilJumps.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisRepWeilJumps.lean#L9-L12

import Mathlib
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_61.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepWeilJumps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory
open Formalism.MainNotions.SumRepresentations.At

theorem GlobalTheory.norm_natCast_padicAlgCl_lt_one (l : ℕ) [Fact l.Prime] : ‖((l : ℕ) : PadicAlgCl l)‖ < 1 := by sorry
