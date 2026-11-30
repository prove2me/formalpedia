-- Prove2me | Theorems.hex_c0.hex_3c.Thm_Formalism_RepresentationBoundsCohomology_JN_wach_ext
-- name    : Formalism.RepresentationBoundsCohomology.JN.wach_ext
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:07:37.210312+00:00
-- url     : https://prove2.me/theorems/c03ce52d-bca8-5497-abb2-6116b814645b
-- title:
--   JN: wach ext
-- statement:
--   The JN construction uses the wach ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HerrComplexInjectivity/HerrComplexProofs/ShortExactSequenceHolds.lean#L113-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HerrComplexInjectivity/HerrComplexProofs/ShortExactSequenceHolds.lean#L113-L119

import Definitions.hex_62.hex_c4.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_Statement
import Definitions.hex_b3.hex_46.Def_Formalism_WachLatticeTwists_WachProductBases_WachConsequencesFurther
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_4f.hex_25.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_ShortExactSequenceHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JN
open Formalism.CoboundaryTransfers Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.N2

theorem Formalism.RepresentationBoundsCohomology.JN.wach_ext {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {B : Base O A} {M : ℕ}
    {D : Type} [AddCommGroup D] [Module A D] [Module O D] [IsScalarTower O A D]
    (V V' : WachMod B M D) (h1 : V.N = V'.N) (h2 : V.φ = V'.φ) (h3 : V.γ = V'.γ) : V = V' := by sorry
