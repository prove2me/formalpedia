-- Prove2me | Theorems.hex_71.hex_e3.Thm_Formalism_L2_LocGap_Gal_normal_of_le_Kur
-- name    : Formalism.L2.LocGap.Gal.normal_of_le_Kur
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:57:29.175934+00:00
-- url     : https://prove2.me/theorems/71e3568c-42ea-5dcf-9798-36ab814a6c44
-- title:
--   Gal: normal of le Kur
-- statement:
--   The Gal construction uses the normal of le Kur property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/FiniteDimensionalQ0.lean#L127-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/FiniteDimensionalQ0.lean#L127-L130

import Mathlib
import Definitions.hex_8c.hex_91.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_NormLeOneIffIsIntegral
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_4e.hex_d9.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalQ0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.LocGap Formalism.L2.LocGap.Gal
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.DiscreteGroups
variable {l : ℕ} [Fact l.Prime]
variable {F : IntermediateField ℚ_[l] (Om l)}

theorem Formalism.L2.LocGap.Gal.normal_of_le_Kur (hF : FiniteDimensional ℚ_[l] F) (hle : F ≤ MaximalUnramifiedExtension l) : Normal ℚ_[l] F := by sorry
