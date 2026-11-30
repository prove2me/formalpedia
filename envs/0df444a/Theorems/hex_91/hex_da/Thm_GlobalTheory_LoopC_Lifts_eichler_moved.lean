-- Prove2me | Theorems.hex_91.hex_da.Thm_GlobalTheory_LoopC_Lifts_eichler_moved
-- name    : GlobalTheory.LoopC.Lifts.eichler_moved
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:37:23.139402+00:00
-- url     : https://prove2.me/theorems/91da781b-7f88-50f0-8bef-8af840e56b63
-- title:
--   Lifts: eichler moved
-- statement:
--   The Lifts construction uses the eichler moved property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsSublatticeLiftsModuloFixingUnipotent.lean#L323-L353
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsSublatticeLiftsModuloFixingUnipotent.lean#L323-L353

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_7d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardBiUnionLe
import Definitions.hex_fa.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralOfUnimodular
import Definitions.hex_12.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LinearFormsBoundedRepresentativesStatement
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_53.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSublatticeLiftsModuloFixingUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical nonZeroDivisors
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.Lifts
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}

theorem GlobalTheory.LoopC.Lifts.eichler_moved {u : D.what₂.Word} {F0 : Fb D u} {Λ : LatV D} (hB : IsBase D u F0)
    (hR : IsRowLat D F0 Λ) (hS' : IsSplit D F0 Λ) {P : LatW D} {v : (D.sp.X 0).V}
    (hv : v ∈ L0X D Λ (lf D F0)) {w : (hS D).V} (hw : w ∈ XLam Λ (lf D F0))
    (χ : P →ₗ[𝓞 D.host.E] (hS D).V) (hχ : ∀ p : P, χ p = (D.sp.X 0).hT v p • w) :
    χ ∈ moved (lf D F0) Λ P := by sorry
