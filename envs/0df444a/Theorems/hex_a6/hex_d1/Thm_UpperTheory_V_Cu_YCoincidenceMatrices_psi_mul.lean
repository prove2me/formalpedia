-- Prove2me | Theorems.hex_a6.hex_d1.Thm_UpperTheory_V_Cu_YCoincidenceMatrices_psi_mul
-- name    : UpperTheory.V.Cu.YCoincidenceMatrices.psi_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:43:33.219665+00:00
-- url     : https://prove2.me/theorems/a6d1107b-39bb-5203-aa8f-50408716c5d1
-- title:
--   YCoincidence Matrices: psi mul
-- statement:
--   The YCoincidence Matrices construction uses the psi mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/PYCoin.lean#L51-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/PYCoin.lean#L51-L55

import Definitions.hex_5a.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_PromodularityCaseThree
import Definitions.hex_77.hex_42.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_PYCoin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
open UpperTheory UpperTheory.V UpperTheory.V.Cu UpperTheory.V.Cu.YCoincidenceMatrices
variable {K : Type} [Field K]

theorem UpperTheory.V.Cu.YCoincidenceMatrices.psi_mul {ι Γ : Type} [Group Γ] (P : PD ι Γ K) (v : ι) (hn : IsLow (P.n v)) (s t : Γ)
    (hs : IsUp (adj (P.n v) * P.r s * P.n v)) (ht : IsUp (adj (P.n v) * P.r t * P.n v)) (i : Fin 4) :
    P.ψ v i (s * t) = P.ψ v i s * P.ψ v i t := by sorry
