-- Prove2me | Theorems.hex_be.hex_22.Thm_GlobalTheory_QuadRecip_exists_signs_of_even
-- name    : GlobalTheory.QuadRecip.exists_signs_of_even
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T17:49:22.213455+00:00
-- url     : https://prove2.me/theorems/be220bb3-1d08-5747-b2a7-2e651864b5f4
-- title:
--   Quad Recip: exists signs of even
-- statement:
--   The Quad Recip construction uses the exists signs of even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlobalIffEtaProd.lean#L155-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlobalIffEtaProd.lean#L155-L170

import Mathlib
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_QuadraticClassFieldTheory
import Definitions.hex_79.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EtaProdEqOfEverywhereNormDiv
import Definitions.hex_15.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlmostNormClassCount
import Definitions.hex_dd.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalIffEtaProd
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
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.QuadRecip
open GlobalTheory.QuadSymbol

theorem GlobalTheory.QuadRecip.exists_signs_of_even (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Algebra.IsQuadraticExtension K L] (hK : IsTotallyReal K) (hL : IsTotallyComplex L)
    (S : Finset (InfinitePlace K)) (hS : Even S.card) :
    ∃ h : Kˣ, (∀ w (hw : w ∈ S), InfinitePlace.embedding_of_isReal (hK.isReal w) (h : K) < 0) ∧
      (∀ w (hw : w ∉ S), 0 < InfinitePlace.embedding_of_isReal (hK.isReal w) (h : K)) ∧
      ∀ v : HeightOneSpectrum (𝓞 K), finDiag K h v ∈ normGroup K L (v.adicCompletion K) := by sorry
