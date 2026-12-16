-- Prove2me | Theorems.hex_78.hex_44.Thm_GlobalTheory_ShFam_Pad_multiplicity_different_eq
-- name    : GlobalTheory.ShFam.Pad.multiplicity_different_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:03:55.202174+00:00
-- url     : https://prove2.me/theorems/78448ae9-86e4-5d28-802c-602901cde96f
-- title:
--   Pad: multiplicity different eq
-- statement:
--   The Pad construction uses the multiplicity different eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MultiplicityDifferentEq.lean#L10-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MultiplicityDifferentEq.lean#L10-L32

import Mathlib
import Definitions.hex_f8.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AmpleOnAbelianBase
import Definitions.hex_7c.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_PadicValNatAbsNormEqZero
import Definitions.hex_d5.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultiplicityDifferentEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain UniqueFactorizationMonoid
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad

theorem GlobalTheory.ShFam.Pad.multiplicity_different_eq (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] {p : ℕ} (hp : p.Prime)
    (w : HeightOneSpectrum (𝓞 E)) (hw : (p : 𝓞 E) ∈ w.asIdeal) :
    (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) : ℝ) = (eWL E w : ℝ) * vDiff E p := by sorry
