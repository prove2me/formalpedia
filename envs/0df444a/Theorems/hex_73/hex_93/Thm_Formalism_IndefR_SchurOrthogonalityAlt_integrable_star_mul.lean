-- Prove2me | Theorems.hex_73.hex_93.Thm_Formalism_IndefR_SchurOrthogonalityAlt_integrable_star_mul
-- name    : Formalism.IndefR.SchurOrthogonalityAlt.integrable_star_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:05:36.472858+00:00
-- url     : https://prove2.me/theorems/73934d72-bced-53dc-9904-4256f481099f
-- title:
--   Schur Orthogonality Alt: integrable star mul
-- statement:
--   The Schur Orthogonality Alt construction uses the integrable star mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SchurOrthogonality.lean#L90-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SchurOrthogonality.lean#L90-L95

import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_d1.hex_06.Def_Formalism_LocalToGlobal_IndefiniteReal_HaarTransfer_SchurClosable
import Definitions.hex_c7.hex_5b.Def_Formalism_LocalToGlobal_IndefiniteReal_SmExpSmulContDiff
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_00.hex_20.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SchurClosable
import Definitions.hex_0f.hex_3b.Def_Formalism_LocalToGlobal_IndefiniteReal_SchurOrthogonality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult
open Filter Topology
open scoped InnerProductSpace ContDiff TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.SchurOrthogonalityAlt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {α : Type*} [MeasurableSpace α] {ν : Measure α}

theorem Formalism.IndefR.SchurOrthogonalityAlt.integrable_star_mul {f g : α → ℂ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    Integrable (fun x => star (f x) * g x) ν := by sorry
