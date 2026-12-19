-- Prove2me | Theorems.hex_4b.hex_62.Thm_GlobalTheory_Ord2_galoisRepRankTwoTateDual_upperTriangular_decompGroup
-- name    : GlobalTheory.Ord2.galoisRepRankTwoTateDual_upperTriangular_decompGroup
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T10:57:54.872676+00:00
-- url     : https://prove2.me/theorems/4b62d1e4-158c-5db7-9017-247f28800979
-- title:
--   Ord2: galois Rep Rank Two Tate Dual upper Triangular decomp Group
-- statement:
--   The Ord2 construction uses the galois Rep Rank Two Tate Dual upper Triangular decomp Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaloisRepRankTwoTateDualUpperTriangularDecomposi.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaloisRepRankTwoTateDualUpperTriangularDecomposi.lean#L7-L11

import Definitions.hex_98.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowMulMemAdd
import Definitions.hex_f4.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisRepRankTwoTateDualUpperTriangularDecomposi
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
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
open GlobalTheory GlobalTheory.Ord2

theorem GlobalTheory.Ord2.galoisRepRankTwoTateDual_upperTriangular_decompGroup : ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (e : ℕ) (S : Finset Pl) (A : ValuationSubring Ω) (W : R2 Ω l), Nf e S A W → ∀ s ∈ Dec (F := ℚ) A, mat (dual1 W) s 1 0 = 0 := by sorry
