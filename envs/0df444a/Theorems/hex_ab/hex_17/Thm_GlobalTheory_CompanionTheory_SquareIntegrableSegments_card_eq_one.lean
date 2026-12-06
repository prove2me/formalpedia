-- Prove2me | Theorems.hex_ab.hex_17.Thm_GlobalTheory_CompanionTheory_SquareIntegrableSegments_card_eq_one
-- name    : GlobalTheory.CompanionTheory.SquareIntegrableSegments.card_eq_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T19:13:29.247552+00:00
-- url     : https://prove2.me/theorems/ab17a5b0-2b4a-5541-972f-7def5ef50b29
-- title:
--   Square Integrable Segments: card eq one
-- statement:
--   The Square Integrable Segments construction uses the card eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SquareIntegrableSingleSegment.lean#L62-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SquareIntegrableSingleSegment.lean#L62-L105

import Mathlib
import Definitions.hex_23.hex_cf.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanNecTemp
import Definitions.hex_b6.hex_e6.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_PropsCos
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_38.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitPowTendstoZeroStatement
import Definitions.hex_19.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralCharacterNormEqPowStatement
import Definitions.hex_5f.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityPosOfSocleStatement
import Definitions.hex_35.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormLtOneOfPowTendstoZeroStatement
import Definitions.hex_09.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExponentLtOfPrecedesStatement
import Definitions.hex_ea.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralCharacterExistsStatement
import Definitions.hex_95.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdLeRevEqProdGe
import Definitions.hex_0a.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultisetAntitoneEnumeration
import Definitions.hex_d6.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightedAntitoneLastNonpos
import Definitions.hex_32.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SquareIntegrableSingleSegment
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SquareIntegrableSegments
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.SquareIntegrableSegments.card_eq_one : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k],
    Zc.LSocleGL k → Zl.CasselmanNecSq k → Zc.LSegExists k → ∀ (𝔪 : Multiset (Segment k)) (N : ℕ) {V : Type}
      [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V), 1 ≤ N → IsSmooth π → π.IsIrreducible →
        IsSqIntCoeff π → IsL 𝔪 π → 𝔪.card = 1 := by sorry
