-- Prove2me | Theorems.hex_76.hex_a4.Thm_GlobalTheory_T_ordinarySelmer_vanishes_of_dual_vanishes
-- name    : GlobalTheory.T.ordinarySelmer_vanishes_of_dual_vanishes
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T18:49:16.890394+00:00
-- url     : https://prove2.me/theorems/76a48347-2a44-5ebb-8ad2-b0400b98c893
-- title:
--   T: ordinary Selmer vanishes of dual vanishes
-- statement:
--   The T construction uses the ordinary Selmer vanishes of dual vanishes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OrdinarySelmerVanishesOfDualVanishesStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OrdinarySelmerVanishesOfDualVanishesStatement.lean#L6-L7

import Definitions.hex_7d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrdinarySelmerVanishesOfDualVanishes
import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_c8.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrdinarySelmerVanishesOfDualVanishesStatement
import Theorems.hex_68.hex_c8.Thm_Formalism_L2_Th1_D_TranslateJetMomentLawAnyIdempotentLevel_dual1
import Theorems.hex_e2.hex_94.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_PH_dual1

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

theorem GlobalTheory.T.ordinarySelmer_vanishes_of_dual_vanishes : GlobalTheory.Mem.LiteralAutomorphy.LitCoh → ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (e : ℕ) (S : Finset Pl) (A : ValuationSubring Ω) (W : R2 Ω l), Nf e S A W → GrZero (dual1 W) A → GrZero W A := by sorry
