-- Prove2me | Theorems.hex_8c.hex_a1.Thm_GlobalTheory_SqTop_OneSqProof_wt_nonneg
-- name    : GlobalTheory.SqTop.OneSqProof.wt_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:41:38.09298+00:00
-- url     : https://prove2.me/theorems/8ca10964-fb40-51bb-88ad-368c35946a47
-- title:
--   One Sq Proof: wt nonneg
-- statement:
--   The One Sq Proof construction uses the wt nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneSqStOfClaims.lean#L95-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneSqStOfClaims.lean#L95-L97

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_c8.hex_a1.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_AuxiliaryPrimeNeTypePrime
import Definitions.hex_53.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumCompLeSumOfInjOn
import Definitions.hex_8b.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRatios
import Definitions.hex_4a.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StepRatioAbsVwProd
import Definitions.hex_67.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LocalArcIntegralityOfCmNormalisedTrivialisation
import Definitions.hex_14.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneSqStOfClaims
import Theorems.hex_ef.hex_7a.Thm_Formalism_FourierDecayAlt_P_B6_wt_nonneg
import Theorems.hex_d5.hex_e0.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_wt_nonneg
import Theorems.hex_cd.hex_e7.Thm_Formalism_FourierDecayAlt_P_Herglotz_wt_nonneg
import Theorems.hex_ae.hex_b1.Thm_Formalism_MainNotions_BridgeLemma_wt_nonneg
import Theorems.hex_47.hex_99.Thm_Formalism_RankGapBounds_LocalQuadraticParts_wt_nonneg
import Theorems.hex_9a.hex_fe.Thm_P2M_Formalism_BasicNotions_Examples__PlOver_wt_nonneg_e00d2eb60a06

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Finset
open Formalism.DivisionValues (vw)
noncomputable section
open GlobalTheory GlobalTheory.SqTop GlobalTheory.SqTop.OneSqProof

theorem GlobalTheory.SqTop.OneSqProof.wt_nonneg {K : Type} [Field K] [NumberField K] [StarRing K] (w : Formalism.PairingDivisionLocalBalance.Pl K) {S : Finset ℕ} {c : ℕ → ℝ}
    (hc : ∀ l ∈ S, 0 ≤ c l) : 0 ≤ Formalism.PairingDivisionLocalBalance.wt S c w := by sorry
