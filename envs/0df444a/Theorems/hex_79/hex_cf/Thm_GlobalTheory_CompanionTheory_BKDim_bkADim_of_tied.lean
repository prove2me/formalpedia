-- Prove2me | Theorems.hex_79.hex_cf.Thm_GlobalTheory_CompanionTheory_BKDim_bkADim_of_tied
-- name    : GlobalTheory.CompanionTheory.BKDim.bkADim_of_tied
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:16:48.27646+00:00
-- url     : https://prove2.me/theorems/79cfdf71-2efa-5602-a884-ca2707c2eaea
-- title:
--   BKDim: bk ADim of tied
-- statement:
--   The BKDim construction uses the bk ADim of tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/TmulOneMemDcris.lean#L233-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/TmulOneMemDcris.lean#L233-L241

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_6b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoRightExact
import Definitions.hex_c8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsComponentEquiv
import Definitions.hex_b3.hex_92.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_LinearRelationExactSequenceDimStatement
import Definitions.hex_f8.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_TmulOneMemDcris
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BKDim

theorem GlobalTheory.CompanionTheory.BKDim.bkADim_of_tied : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P),
    LocTied l P AI → ∀ K : FinExt l, LocalSituation.bkADim (P.PD K) := by sorry
