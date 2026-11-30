-- Prove2me | Theorems.hex_93.hex_46.Thm_LateralTheory_CohomologicalPurity_LeafEtPf_etale_main
-- name    : LateralTheory.CohomologicalPurity.LeafEtPf.etale_main
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:32:30.548034+00:00
-- url     : https://prove2.me/theorems/93460fbd-35a0-587e-ad1b-15fd2c89992d
-- title:
--   Leaf Et Pf: etale main
-- statement:
--   The Leaf Et Pf construction uses the etale main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafEtPf.lean#L8-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafEtPf.lean#L8-L60

import Definitions.hex_83.hex_99.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChartCut
import Definitions.hex_62.hex_1c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafEtPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct KaehlerDifferential
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.LeafEtPf

theorem LateralTheory.CohomologicalPurity.LeafEtPf.etale_main (n : ℕ) (R A ι : Type) [CommRing R] [CommRing A] [Algebra R A] [Fintype ι] (z : ι → A)
    (hn : Fintype.card ι = n) (hA : Algebra.IsStandardSmoothOfRelativeDimension n R A)
    (hspan : Submodule.span A (Set.range fun k => KaehlerDifferential.D R A (z k)) = ⊤) :
    (MvPolynomial.eval₂Hom (algebraMap R A) z).Etale := by sorry
