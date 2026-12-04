-- Prove2me | Theorems.hex_a1.hex_d6.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_opOrder_le
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.opOrder_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:55:10.872645+00:00
-- url     : https://prove2.me/theorems/a1d6d1d8-d9f0-51a7-94ba-3f3b2cd3a720
-- title:
--   Normal Form Relations: op Order le
-- statement:
--   The Normal Form Relations construction uses the op Order le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/NfTieHatSOf.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/NfTieHatSOf.lean#L12-L17

import Definitions.hex_69.hex_34.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_EvQTrJBFF
import Definitions.hex_13.hex_37.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFFinal
import Definitions.hex_ae.hex_36.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_Vander
import Definitions.hex_a5.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFCoreNS
import Definitions.hex_a0.hex_45.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NfTieHatSOf
import Theorems.hex_a0.hex_17.Thm_Formalism_FourierDecayAlt_P_DifferentialOperatorClasses_opOrder_le
import Theorems.hex_8c.hex_ad.Thm_Formalism_FourierDecayAlt_P_WordLiftInduction_word

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.MainStatements.NFTie
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
noncomputable section

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.opOrder_le {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] {o : ℕ} (Dop : B.DiffOp k r Wp Wq)
    (h : ∀ T ∈ Dop, T.word.length ≤ o) : B.opOrder Dop ≤ o := by sorry
