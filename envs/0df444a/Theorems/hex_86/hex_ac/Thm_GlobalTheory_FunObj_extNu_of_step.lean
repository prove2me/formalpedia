-- Prove2me | Theorems.hex_86.hex_ac.Thm_GlobalTheory_FunObj_extNu_of_step
-- name    : GlobalTheory.FunObj.extNu_of_step
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:03:49.242323+00:00
-- url     : https://prove2.me/theorems/86acd947-f32d-5b6d-94f9-2e8745e3d912
-- title:
--   Fun Obj: ext Nu of step
-- statement:
--   The Fun Obj construction uses the ext Nu of step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighestWeightBelow.lean#L589-L599
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighestWeightBelow.lean#L589-L599

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker
open GlobalTheory GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Finset
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} (G : ChiGrid.GridData L sc)

theorem GlobalTheory.FunObj.extNu_of_step (p : Pair T) (ha : 0 < (G.V p.small).rank) (hab : (G.V p.small).rank ≤ (G.V p.big).rank)
    (hs : ∀ τ (r : Fin (G.V p.big).rank), (wt G p.big τ).natW r = if h : r.1 < (G.V p.small).rank then
      (wt G p.small τ).natW ⟨r.1, h⟩ + (wt G p.big τ).natW ⟨(G.V p.small).rank - 1, by omega⟩ else 0) (τ) (r) :
    (wt G p.big τ).natW r =
      extNu (G.V p.big).rank (fun τ r => (wt G p.small τ).natW r + nuEnd G p τ) τ r := by sorry
