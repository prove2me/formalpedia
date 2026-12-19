-- Prove2me | Theorems.hex_83.hex_1f.Thm_P2M_GlobalTheory_Ord2_TorsBound_natCast_ne_zero__6940c8cb7108
-- name    : P2M_GlobalTheory_Ord2_TorsBound_natCast_ne_zero__6940c8cb7108
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T13:58:03.323676+00:00
-- url     : https://prove2.me/theorems/831f6fa6-57bc-5aac-88ef-8bff01533fb6
-- title:
--   P2 M Global Theory Ord2 Tors Bound nat Cast ne zero  6940c8cb7108: P2 M Global Theory Ord2 Tors Bound nat Cast ne zero  6940c8cb7108
-- statement:
--   The P2 M Global Theory Ord2 Tors Bound nat Cast ne zero  6940c8cb7108 construction uses the P2 M Global Theory Ord2 Tors Bound nat Cast ne zero  6940c8cb7108 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CardPrimePowTorsionSelmerClassesModPrimePowBound.lean#L17-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CardPrimePowTorsionSelmerClassesModPrimePowBound.lean#L17-L17

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_59.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SelNZero
import Definitions.hex_c4.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductDualTwistIsTwoCocycleUnramified
import Definitions.hex_51.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductCoboundaryMod
import Definitions.hex_f4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemIntegersOfNormLeOne
import Definitions.hex_8b.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoLevFacts
import Definitions.hex_c9.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardPrimePowTorsionSelmerClassesModPrimePowBound
import Theorems.hex_a5.hex_90.Thm_P2M_Formalism_DivisionValues_PlaceSumConjugation_natCast_ne_zero__72e1bc708076

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.TorsBound
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_Ord2_TorsBound_natCast_ne_zero__6940c8cb7108 : ((l : ℕ) : Qbar l) ≠ 0 := by sorry

alias «GlobalTheory».«Ord2».«TorsBound».«natCast_ne_zero'» := P2M_GlobalTheory_Ord2_TorsBound_natCast_ne_zero__6940c8cb7108
