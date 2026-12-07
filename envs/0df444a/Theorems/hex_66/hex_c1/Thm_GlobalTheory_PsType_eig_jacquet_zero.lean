-- Prove2me | Theorems.hex_66.hex_c1.Thm_GlobalTheory_PsType_eig_jacquet_zero
-- name    : GlobalTheory.PsType.eig_jacquet_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T20:46:18.646173+00:00
-- url     : https://prove2.me/theorems/66c19b20-2565-564c-be48-c4b8ea9dda88
-- title:
--   Ps Type: eig jacquet zero
-- statement:
--   The Ps Type construction uses the eig jacquet zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/JacquetModuleMaximalParabolicPrincipalSeriesType.lean#L37-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/JacquetModuleMaximalParabolicPrincipalSeriesType.lean#L37-L60

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_6f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EigenvectorEqZeroOfMemTwistedSpanChainStatement
import Definitions.hex_c2.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwistedJacquetKernelMemTwistedSpanFiniteStageStatement
import Definitions.hex_45.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesCongruenceSubgroupSmoothCharacterStatement
import Definitions.hex_f8.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsStripClearingUpperRightPrincipalSeriesCongStatement
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjBlockLowerMemPrincipalSeriesCongruenceStatement
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeNotIntertwineOutsideStatement
import Definitions.hex_bc.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompactSubgroupSmoothCharacterDatumMonotoneStatement
import Definitions.hex_85.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesUnipotentStripPropertiesStatement
import Definitions.hex_59.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StripsExhaustParabolicUnipotentRadicalStatement
import Definitions.hex_09.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeCharacterMulStatement
import Definitions.hex_f9.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JacquetModuleMaximalParabolicPrincipalSeriesType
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

theorem GlobalTheory.PsType.eig_jacquet_zero : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (r t : ℕ) (ψ : Fin (r + t) → kˣ →* ℂˣ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin (r + t)) k) V), IsSmooth π → (∀ i, IsSmoothChar (ψ i)) → Ordered ψ → Cut ψ r → ∀ v ∈ twKer π (unipRad k (two (stdSum (rfl : r + t = r + t)))) 1, IsEig π (grp ψ) (theta ψ) v → v = 0 := by sorry
