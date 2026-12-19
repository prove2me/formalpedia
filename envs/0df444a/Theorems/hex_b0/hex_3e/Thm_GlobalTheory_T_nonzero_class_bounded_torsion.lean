-- Prove2me | Theorems.hex_b0.hex_3e.Thm_GlobalTheory_T_nonzero_class_bounded_torsion
-- name    : GlobalTheory.T.nonzero_class_bounded_torsion
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T11:58:32.154793+00:00
-- url     : https://prove2.me/theorems/b03e43de-278c-5ba0-a03b-81d5dc0f02df
-- title:
--   T: nonzero class bounded torsion
-- statement:
--   The T construction uses the nonzero class bounded torsion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NonzeroClassBoundedTorsionStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NonzeroClassBoundedTorsionStatement.lean#L9-L10

import Mathlib
import Definitions.hex_e5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonzeroClassBoundedTorsion
import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_59.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SelNZero
import Definitions.hex_25.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonzeroClassBoundedTorsionStatement
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_c1.hex_dd.Thm_Formalism_FourierDecayAlt_P_Qx5_Z1
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.nonzero_class_bounded_torsion : ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (W : R2 Ω l) (c : Coef l) (Y : G ℚ Ω → Fin 2 → Qbar l), (∀ s i j, mat W s i j ∈ c.O) → Y ∈ Z1 (Loc.colRep W) → (∀ s i, Y s i ∈ c.O) → Y ∉ ReciprocityTheory.Gal.B1 (Loc.colRep W) → ∃ k0 : ℕ, ∀ (n : ℕ) (a : Qbar l), a ∈ c.O → Cob1 c n W ⊤ (fun s => a • Y s) → Cg n (a * ((l : ℕ) : Qbar l) ^ k0) 0 := by sorry
