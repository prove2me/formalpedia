-- Prove2me | Theorems.hex_95.hex_3e.Thm_GlobalTheory_FunExt_Inhab_ncard_primesOver_threeZ
-- name    : GlobalTheory.FunExt.Inhab.ncard_primesOver_threeZ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:00:50.576854+00:00
-- url     : https://prove2.me/theorems/953ecb3d-ee85-5132-a70a-f50a5f9cedbf
-- title:
--   Inhab: ncard primes Over three Z
-- statement:
--   The Inhab construction uses the ncard primes Over three Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NcardPrimesOverThreeZ.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NcardPrimesOverThreeZ.lean#L30-L36

import Mathlib
import Definitions.hex_f1.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsOrbitProd
import Definitions.hex_c1.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FieldCompatibleIffWdRel
import Definitions.hex_6d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NcardPrimesOverThreeZ
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.CuspRep
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.FunExt GlobalTheory.FunExt.Inhab

theorem GlobalTheory.FunExt.Inhab.ncard_primesOver_threeZ : (threeZ.primesOver (𝓞 QI)).ncard = 1 := by sorry
