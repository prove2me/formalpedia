-- Prove2me | Theorems.hex_af.hex_07.Thm_GlobalTheory_ToricFactor_ne_of_split
-- name    : GlobalTheory.ToricFactor.ne_of_split
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:28:25.130238+00:00
-- url     : https://prove2.me/theorems/af074568-c9ed-556f-8cc8-af0bc7eedf49
-- title:
--   Toric Factor: ne of split
-- statement:
--   The Toric Factor construction uses the ne of split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PropEOfAdmissible.lean#L167-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PropEOfAdmissible.lean#L167-L171

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_dc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ToNatAddValMul
import Definitions.hex_40.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PropEOfAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open scoped TensorProduct
open GlobalTheory GlobalTheory.ToricFactor
variable {R : Ranks} {H : Host R}

theorem GlobalTheory.ToricFactor.ne_of_split {P P' : PlE H} (hs : IsSplitPl H P) (h : IsConjPl H P P') : P ≠ P' := by sorry
