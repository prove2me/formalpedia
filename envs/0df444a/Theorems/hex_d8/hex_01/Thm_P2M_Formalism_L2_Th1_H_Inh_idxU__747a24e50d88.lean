-- Prove2me | Theorems.hex_d8.hex_01.Thm_P2M_Formalism_L2_Th1_H_Inh_idxU__747a24e50d88
-- name    : P2M_Formalism_L2_Th1_H_Inh_idxU__747a24e50d88
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:01:37.778565+00:00
-- url     : https://prove2.me/theorems/d80165b6-f884-537b-9a46-443d4674bd9f
-- title:
--   P2 M Formalism L2 Th1 H Inh idx U  747a24e50d88: P2 M Formalism L2 Th1 H Inh idx U  747a24e50d88
-- statement:
--   The P2 M Formalism L2 Th1 H Inh idx U  747a24e50d88 construction uses the P2 M Formalism L2 Th1 H Inh idx U  747a24e50d88 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/QuadraticSemicharacters/CayleyGaussianIntegrals/CayleyGaussianIntegralsCongrFact.lean#L137-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/QuadraticSemicharacters/CayleyGaussianIntegrals/CayleyGaussianIntegralsCongrFact.lean#L137-L149

import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_7c.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_CayleyGaussianIntegralsCongrFact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H Formalism.L2.Th1.H.Inh
open Formalism.L2.Th1.H
open Formalism.L2.Th1.F (cmPair cmTheta)

theorem P2M_Formalism_L2_Th1_H_Inh_idxU__747a24e50d88 (m : Type) [Finite m] :
    relIdx (stdLat L7 m) (imgLat (smulU m : (m → ℂ) →ₗ[ℂ] (m → ℂ)) (stdLat L7 m)) ≠ 0 := by sorry

alias «Formalism».«L2».«Th1».«H».«Inh».«idxU₁» := P2M_Formalism_L2_Th1_H_Inh_idxU__747a24e50d88
