-- Prove2me | Theorems.hex_bc.hex_22.Thm_GlobalTheory_Ord2_bk_unr_gr
-- name    : GlobalTheory.Ord2.bk_unr_gr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T14:42:18.257789+00:00
-- url     : https://prove2.me/theorems/bc22d60e-a72f-5f35-84b6-b618240c9235
-- title:
--   Ord2: bk unr gr
-- statement:
--   The Ord2 construction uses the bk unr gr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/BlochKatoCocycleUnramifiedAndGreenbergOrdinary.lean#L13-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/BlochKatoCocycleUnramifiedAndGreenbergOrdinary.lean#L13-L66

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CrystallineClassRestrictDecompositionGroupStatement
import Definitions.hex_83.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasWeightNegOfCyclotomicPowOnInertiaStatement
import Definitions.hex_5e.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CrystallineCocycleCoboundaryOfNegativeWeightStatement
import Definitions.hex_8e.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BlochKatoCocycleUnramifiedAndGreenbergOrdinary
import Theorems.hex_c1.hex_dd.Thm_Formalism_FourierDecayAlt_P_Qx5_Z1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2

theorem GlobalTheory.Ord2.bk_unr_gr : Loc.LocalPublishedTheorems → ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (e : ℕ) (S : Finset Pl) (A : ValuationSubring Ω) (W : R2 Ω l), Nf e S A W → ∀ z ∈ Z1 (Loc.colRep W), IsBK l (Loc.colRep W) z → Unr W z ∧ Gr W A z := by sorry
