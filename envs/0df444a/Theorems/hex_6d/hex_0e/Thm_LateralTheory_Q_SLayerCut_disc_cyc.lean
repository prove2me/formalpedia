-- Prove2me | Theorems.hex_6d.hex_0e.Thm_LateralTheory_Q_SLayerCut_disc_cyc
-- name    : LateralTheory.Q.SLayerCut.disc_cyc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:05:15.800681+00:00
-- url     : https://prove2.me/theorems/6d0e4220-a134-5dfb-acf0-a7d6fea3842a
-- title:
--   SLayer Cut: disc cyc
-- statement:
--   The SLayer Cut construction uses the disc cyc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SLayerCut.lean#L11-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SLayerCut.lean#L11-L38

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_6b.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_ExistsDescends
import Definitions.hex_2c.hex_a6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_Rootdeg
import Definitions.hex_94.hex_52.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SLayerCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Polynomial UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Tower
open LateralTheory LateralTheory.Q LateralTheory.Q.SLayerCut

theorem LateralTheory.Q.SLayerCut.disc_cyc (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L'] (N : ℕ)
    (hN : N ≠ 0) [hc : IsCyclotomicExtension {N} L L'] :
    (discr L').natAbs ≤ (discr L).natAbs ^ Module.finrank L L' * N ^ Module.finrank ℚ L' := by sorry
