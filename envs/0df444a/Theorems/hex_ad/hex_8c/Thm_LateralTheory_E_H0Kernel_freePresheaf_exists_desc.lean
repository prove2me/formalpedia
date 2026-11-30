-- Prove2me | Theorems.hex_ad.hex_8c.Thm_LateralTheory_E_H0Kernel_freePresheaf_exists_desc
-- name    : LateralTheory.E.H0Kernel.freePresheaf_exists_desc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:19:31.586925+00:00
-- url     : https://prove2.me/theorems/ad8cb288-5508-5ad9-b8cf-9b3398f48dd9
-- title:
--   H0 Kernel: free Presheaf exists desc
-- statement:
--   The H0 Kernel construction uses the free Presheaf exists desc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/BoundaryKernel/Formal.lean#L89-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/BoundaryKernel/Formal.lean#L89-L100

import Mathlib
import Definitions.hex_92.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_BoundaryKernel_Formal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite
open LateralTheory LateralTheory.E LateralTheory.E.H0Kernel
universe w v u
variable {S : Type u} [Category.{0} S] (J : GrothendieckTopology S) (R : Type 1) [Ring R]
variable {R}

theorem LateralTheory.E.H0Kernel.freePresheaf_exists_desc {U : S} {F : Sᵒᵖ ⥤ ModuleCat.{1} R} (t : F.obj (op U)) :
    ∃ f : (FP R).obj U ⟶ F, f.app (op U) (gen (𝟙 U)) = t := by sorry
