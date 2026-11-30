-- Prove2me | Theorems.hex_cf.hex_d4.Thm_GlobalTheory_TameInertiaChars_charpoly_of_basis
-- name    : GlobalTheory.TameInertiaChars.charpoly_of_basis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:08:56.281277+00:00
-- url     : https://prove2.me/theorems/cfd4116a-20d8-5a02-8361-68502ac2e836
-- title:
--   Tame Inertia Chars: charpoly of basis
-- statement:
--   The Tame Inertia Chars construction uses the charpoly of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCharsOfTameLpDim.lean#L27-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCharsOfTameLpDim.lean#L27-L35

import Mathlib
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_ef.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCharsOfTameLpDim
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.SmGL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.TameInertiaChars

theorem GlobalTheory.TameInertiaChars.charpoly_of_basis {n : ℕ} (f : Module.End ℂ (Fin n → ℂ)) (B : Module.Basis (Fin n) ℂ (Fin n → ℂ))
    (c : Fin n → ℂ) (hB : ∀ j, f (B j) = c j • B j) : f.charpoly = ∏ j, (X - C (c j)) := by sorry
