-- Prove2me | Theorems.hex_a1.hex_47.Thm_P2M_GlobalTheory_Ord2_FrobCob_eps_mul__37c1e22b995d
-- name    : P2M_GlobalTheory_Ord2_FrobCob_eps_mul__37c1e22b995d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T12:23:16.925069+00:00
-- url     : https://prove2.me/theorems/a147dc32-de12-5b92-aacc-6dff7c7c9d64
-- title:
--   P2 M Global Theory Ord2 Frob Cob eps mul  37c1e22b995d: P2 M Global Theory Ord2 Frob Cob eps mul  37c1e22b995d
-- statement:
--   The P2 M Global Theory Ord2 Frob Cob eps mul  37c1e22b995d construction uses the P2 M Global Theory Ord2 Frob Cob eps mul  37c1e22b995d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TwoCocycleModPowCoboundaryOfFrobeniusSplit.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TwoCocycleModPowCoboundaryOfFrobeniusSplit.lean#L33-L34

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_51.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductCoboundaryMod
import Definitions.hex_8a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwoCocycleModPowCoboundaryOfFrobeniusSplit
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s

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
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.FrobCob
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_Ord2_FrobCob_eps_mul__37c1e22b995d (s t : G ℚ Ω) : eps l (s * t) = eps l s * eps l t := by sorry

alias «GlobalTheory».«Ord2».«FrobCob».«eps_mul'» := P2M_GlobalTheory_Ord2_FrobCob_eps_mul__37c1e22b995d
