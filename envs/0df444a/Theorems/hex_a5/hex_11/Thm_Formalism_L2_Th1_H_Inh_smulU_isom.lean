-- Prove2me | Theorems.hex_a5.hex_11.Thm_Formalism_L2_Th1_H_Inh_smulU_isom
-- name    : Formalism.L2.Th1.H.Inh.smulU_isom
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:45:18.05436+00:00
-- url     : https://prove2.me/theorems/a511a376-a5be-5d83-9a25-c25a99314a6b
-- title:
--   Inh: smul U isom
-- statement:
--   The Inh construction uses the smul U isom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/QuadraticSemicharacters/CayleyGaussianIntegrals/CayleyGaussianIntegralsCongrFact.lean#L129-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/QuadraticSemicharacters/CayleyGaussianIntegrals/CayleyGaussianIntegralsCongrFact.lean#L129-L131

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

theorem Formalism.L2.Th1.H.Inh.smulU_isom (m : Type) [Fintype m] [DecidableEq m] :
    IsIsom (stdH L7 m) (stdH L7 m) (smulU m : (m → ℂ) →ₗ[ℂ] (m → ℂ)) := by sorry
