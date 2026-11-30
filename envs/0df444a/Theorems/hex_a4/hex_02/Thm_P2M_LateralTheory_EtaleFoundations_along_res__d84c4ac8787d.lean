-- Prove2me | Theorems.hex_a4.hex_02.Thm_P2M_LateralTheory_EtaleFoundations_along_res__d84c4ac8787d
-- name    : P2M_LateralTheory_EtaleFoundations_along_res__d84c4ac8787d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:55:45.836239+00:00
-- url     : https://prove2.me/theorems/a40296e8-f974-5d0b-b04b-0a28dfbd02f2
-- title:
--   P2 M Lateral Theory Etale Foundations along res  d84c4ac8787d: P2 M Lateral Theory Etale Foundations along res  d84c4ac8787d
-- statement:
--   The P2 M Lateral Theory Etale Foundations along res  d84c4ac8787d construction uses the P2 M Lateral Theory Etale Foundations along res  d84c4ac8787d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/CcAwFlipPf.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/CcAwFlipPf.lean#L34-L37

import Definitions.hex_24.hex_b4.Def_Development_EtaleCohomology_TateTwists_CcCupFlipPf
import Definitions.hex_4d.hex_af.Def_Development_EtaleCohomology_TateTwists_CupflipHomotopyPf
import Definitions.hex_73.hex_88.Def_Development_EtaleCohomology_TateTwists_EtaleFreeModuleCohomologyHomOfComponents
import Definitions.hex_11.hex_cb.Def_Development_EtaleCohomology_TateTwists_EtaleCochainComplexBasicPropertiesOfComponents
import Definitions.hex_99.hex_eb.Def_Development_EtaleCohomology_TateTwists_EtaleEvaluationMapConstructionOfComponents
import Definitions.hex_0c.hex_3b.Def_Development_EtaleCohomology_TateTwists_CcAwFlipPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations

theorem P2M_LateralTheory_EtaleFoundations_along_res__d84c4ac8787d {E : Spc} {p N : ℕ} {V U : Scheme.{0}} (g : V ⟶ U) (x : Sx E N U)
    (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk N) : (x.along θ).res g = (x.res g).along θ := by sorry

alias «LateralTheory».«EtaleFoundations».«along_res'» := P2M_LateralTheory_EtaleFoundations_along_res__d84c4ac8787d
