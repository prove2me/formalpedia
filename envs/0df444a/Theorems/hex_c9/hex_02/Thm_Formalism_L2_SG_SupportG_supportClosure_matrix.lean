-- Prove2me | Theorems.hex_c9.hex_02.Thm_Formalism_L2_SG_SupportG_supportClosure_matrix
-- name    : Formalism.L2.SG.SupportG.supportClosure_matrix
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:45:17.504881+00:00
-- url     : https://prove2.me/theorems/c902a6f6-d365-5df9-a81d-ab4d2edbdcf8
-- title:
--   Support G: support Closure matrix
-- statement:
--   The Support G construction uses the support Closure matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/SupportG.lean#L17-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/SupportG.lean#L17-L48

import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Definitions.hex_e2.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_SupportG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.SupportG
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel
open scoped BigOperators ComplexOrder
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.SG.SupportG.supportClosure_matrix {ι Θ : Type*} [Fintype ι] [Fintype Θ] (v : Θ → ι → ℂ) (a dens : Θ → ℝ) (Dsup : ℝ) (n : ι → ℝ)
    (ha : ∀ θ, 0 ≤ a θ) (hd : ∀ θ, dens θ ≤ Dsup) (hn : ∀ x, 0 < n x)
    (hsupp : ∀ θ x y, v θ x ≠ 0 → v θ y ≠ 0 → n x = n y) :
    ((Dsup : ℂ) • (Matrix.of fun x y => ∑ θ, (a θ : ℂ) * v θ x * star (v θ y)) -
      Matrix.of fun x y => ((n x : ℂ) * ∑ θ, (dens θ : ℂ) * (a θ : ℂ) * v θ x * star (v θ y)) /
        ((Real.sqrt (n x * n y) : ℝ) : ℂ)).PosSemidef := by sorry
