-- Prove2me | Theorems.hex_97.hex_2c.Thm_GlobalTheory_Core_Rk_ValLaw_jetMap_mem_VV
-- name    : GlobalTheory.Core.Rk.ValLaw.jetMap_mem_VV
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T22:22:46.717106+00:00
-- url     : https://prove2.me/theorems/972cb692-f9f7-5b76-8ebc-0e0e50fc8c00
-- title:
--   Val Law: jet Map mem VV
-- statement:
--   The Val Law construction uses the jet Map mem VV property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/KmapMemValCTrue.lean#L24-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/KmapMemValCTrue.lean#L24-L33

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_BuiltCols
import Definitions.hex_ea.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JetStepEqZeroExample
import Definitions.hex_2e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KmapOfOkOfVecP
import Definitions.hex_c4.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueChainComplexFormsStabiliserLaw
import Definitions.hex_09.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KmapMemValCTrue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Core.Rk
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.ValLaw
open Formalism.L2.Ker
open GlobalTheory.GO.ChSrc (trueWt nuEnd sS sD polFn fnPol)
open Formalism.L2.Forms (fnOf shiftOf ValC CSpan)
variable {X : Fields} {R : Ranks}

theorem GlobalTheory.Core.Rk.ValLaw.jetMap_mem_VV (hc : X.Tau → HCParam R) {i : ℕ} (hi : i < R.m)
    (J : (DVar X.Tau (R.N i) (R.N (i + 1)) →₀ ℕ) → ℂ) (P : Pol ℂ X.Tau (R.N i)) (hP : P ∈ VV ℂ (trueWt hc i)) :
    jetMap J (nuEnd hc i) P ∈ VV ℂ (trueWt hc (i + 1)) := by sorry
