-- Prove2me | Theorems.hex_54.hex_2f.Thm_GlobalTheory_T_genericUnipotentCharacterAtSide_eq_thetaSide
-- name    : GlobalTheory.T.genericUnipotentCharacterAtSide_eq_thetaSide
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:59:42.134898+00:00
-- url     : https://prove2.me/theorems/542f6963-69b2-55aa-b3af-906be2ffe590
-- title:
--   T: generic Unipotent Character At Side eq theta Side
-- statement:
--   The T construction uses the generic Unipotent Character At Side eq theta Side property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GenericUnipotentCharacterAtSideEqThetaSideStatement.lean#L7-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GenericUnipotentCharacterAtSideEqThetaSideStatement.lean#L7-L12

import Mathlib
import Definitions.hex_48.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericUnipotentCharacterAtSideEqThetaSide
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_05.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericUnipotentCharacterAtSideEqThetaSideStatement
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.genericUnipotentCharacterAtSide_eq_thetaSide : ∀ (D : D7) (S : RatDat D.ntw) (In : RatIn D S) (T : TwR D.LL0 D.nd),
    (∀ x : D.LL0, star (x : D.what₂.LL) ∈ D.LL0) →
    (∀ i b (u : Formalism.IndefR.NX.U D.nd), psiUT D T In.θ i b u = psiUOf D.nd (NX.xiRed D)
      (thSide D.host.g (fun k => (Units.map (readT D T i true).toMonoidHom).comp (In.θ k)) b) u) ∧
    (2 ≤ D.R.r → ∀ i k, (Units.map (readT D T i true).toMonoidHom).comp (In.θ k) ≠ 1) := by sorry
