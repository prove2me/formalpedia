-- Prove2me | Theorems.hex_c0.hex_ef.Thm_GlobalTheory_TwOrbUnimod_herm_smul_left
-- name    : GlobalTheory.TwOrbUnimod.herm_smul_left
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T18:51:54.946562+00:00
-- url     : https://prove2.me/theorems/c0ef764d-a020-523b-90c4-fd720e3dff86
-- title:
--   Tw Orb Unimod: herm smul left
-- statement:
--   The Tw Orb Unimod construction uses the herm smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedConjIntegralIffLatticeUnimodular.lean#L113-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedConjIntegralIffLatticeUnimodular.lean#L113-L115

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_44.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulHomInjective
import Definitions.hex_25.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConjIntegralIffLatticeUnimodular
import Theorems.hex_be.hex_9b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HeisenbergWeilMatrices_herm_smul_left
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_d9.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_smul_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.TwOrbUnimod
open GlobalTheory.TwOrbLat
variable {K : GlobalTheory.UnitLemma.UQ} (B : GlobalTheory.UnitLemma.InvAlg K) (β : B.A) {a : ℕ}

theorem GlobalTheory.TwOrbUnimod.herm_smul_left (t : K.E) (y z : B.A) : B.herm β (t • y) z = t * B.herm β y z := by sorry
