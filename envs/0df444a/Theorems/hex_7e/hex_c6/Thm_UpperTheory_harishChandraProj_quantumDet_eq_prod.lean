-- Prove2me | Theorems.hex_7e.hex_c6.Thm_UpperTheory_harishChandraProj_quantumDet_eq_prod
-- name    : UpperTheory.harishChandraProj_quantumDet_eq_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:33:20.558152+00:00
-- url     : https://prove2.me/theorems/7ec6f670-d5d0-53cf-b548-237f8949e7c7
-- title:
--   Upper Theory: harish Chandra Proj quantum Det eq prod
-- statement:
--   The Upper Theory construction uses the harish Chandra Proj quantum Det eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/HarishChandraProjQuantumDetEqProd.lean#L48-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/HarishChandraProjQuantumDetEqProd.lean#L48-L73

import Definitions.hex_3e.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CuspidalFiniteness_HasUnivOfStep
import Definitions.hex_5d.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_HarishChandraProjQuantumDetEqProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

open GroundTheory.Automorphic.HarishChandra UpperTheory.V.Af.CuspFin

theorem UpperTheory.harishChandraProj_quantumDet_eq_prod :
    ∀ (n : ℕ) (u : ℂ), GroundTheory.Automorphic.HarishChandra.hcProjLin (Formalism.REAL.qdet (fun i j : Fin n => GroundTheory.Automorphic.HarishChandra.e (i, j)) u) = ∏ k : Fin n, (MvPolynomial.C (u - (k : ℂ)) + MvPolynomial.X k) := by sorry
