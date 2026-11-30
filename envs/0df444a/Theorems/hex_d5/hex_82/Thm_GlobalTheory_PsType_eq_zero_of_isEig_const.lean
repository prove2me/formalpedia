-- Prove2me | Theorems.hex_d5.hex_82.Thm_GlobalTheory_PsType_eq_zero_of_isEig_const
-- name    : GlobalTheory.PsType.eq_zero_of_isEig_const
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:25:10.415286+00:00
-- url     : https://prove2.me/theorems/d58263d1-f91e-5426-96d0-ef397090e07b
-- title:
--   Ps Type: eq zero of is Eig const
-- statement:
--   The Ps Type construction uses the eq zero of is Eig const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/JacquetKernelEigenvectorEqZeroOfConstCharacter.lean#L9-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/JacquetKernelEigenvectorEqZeroOfConstCharacter.lean#L9-L36

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_f8.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SphericalVectorNotInBorelJacquetKernelStatement
import Definitions.hex_03.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeConstantFamilyDetCharacterStatement
import Definitions.hex_ec.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JacquetKernelEigenvectorEqZeroOfConstCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
open GlobalTheory GlobalTheory.PsType

theorem GlobalTheory.PsType.eq_zero_of_isEig_const : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (χ : kˣ →* ℂˣ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V), IsSmooth π → IsSmoothChar χ → ∀ v ∈ twKer π (unipB k (Fin n)) 1, IsEig π (grp fun _ => χ) (theta fun _ => χ) v → v = 0 := by sorry
