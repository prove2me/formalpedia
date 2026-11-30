-- Prove2me | Theorems.hex_a0.hex_95.Thm_GlobalTheory_GaloisFromAdm_placesOver_finite
-- name    : GlobalTheory.GaloisFromAdm.placesOver_finite
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:40:38.873309+00:00
-- url     : https://prove2.me/theorems/a0954200-75ee-53e9-a394-7f5dc85411f1
-- title:
--   Galois From Adm: places Over finite
-- statement:
--   The Galois From Adm construction uses the places Over finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisRepsCuspidal.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisRepsCuspidal.lean#L10-L13

import Mathlib
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_fa.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepsCuspidal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
noncomputable section
open GlobalTheory GlobalTheory.GaloisFromAdm

theorem GlobalTheory.GaloisFromAdm.placesOver_finite (D : D7) (l : ℕ) (hl : l ≠ 0) : (placesOver D.host.E l).Finite := by sorry
