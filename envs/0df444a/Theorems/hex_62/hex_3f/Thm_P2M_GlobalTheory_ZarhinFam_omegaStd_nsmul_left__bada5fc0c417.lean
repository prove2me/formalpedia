-- Prove2me | Theorems.hex_62.hex_3f.Thm_P2M_GlobalTheory_ZarhinFam_omegaStd_nsmul_left__bada5fc0c417
-- name    : P2M_GlobalTheory_ZarhinFam_omegaStd_nsmul_left__bada5fc0c417
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:37:33.084193+00:00
-- url     : https://prove2.me/theorems/623f2e7f-8e27-56cc-be11-9601f13ee443
-- title:
--   P2 M Global Theory Zarhin Fam omega Std nsmul left  bada5fc0c417: P2 M Global Theory Zarhin Fam omega Std nsmul left  bada5fc0c417
-- statement:
--   The P2 M Global Theory Zarhin Fam omega Std nsmul left  bada5fc0c417 construction uses the P2 M Global Theory Zarhin Fam omega Std nsmul left  bada5fc0c417 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZarhinSymplecticTransferBijectiveMod.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZarhinSymplecticTransferBijectiveMod.lean#L9-L13

import Mathlib
import Definitions.hex_46.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaOK
import Definitions.hex_98.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInclusionCyclotomicAwayRingFiniteEtale
import Definitions.hex_c2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinSymplecticTransferBijectiveMod
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.SiegelTor GlobalTheory.EndLoc
open GlobalTheory GlobalTheory.ZarhinFam

theorem P2M_GlobalTheory_ZarhinFam_omegaStd_nsmul_left__bada5fc0c417 {h : ℕ} (M : ℕ) (a b : Fin h ⊕ Fin h → ℤ) :
    omegaStd (M • a) b = (M : ℤ) * omegaStd a b := by sorry

alias «GlobalTheory».«ZarhinFam».«omegaStd_nsmul_left'» := P2M_GlobalTheory_ZarhinFam_omegaStd_nsmul_left__bada5fc0c417
