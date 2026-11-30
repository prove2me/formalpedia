-- Prove2me | Theorems.hex_a4.hex_4f.Thm_LateralTheory_EtaleFoundations_GenIsoInj_sgl_smul_eq_zero
-- name    : LateralTheory.EtaleFoundations.GenIsoInj.sgl_smul_eq_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:29:14.727073+00:00
-- url     : https://prove2.me/theorems/a44f6e07-7fcc-515a-943a-c71bb7c5b454
-- title:
--   Gen Iso Inj: sgl smul eq zero
-- statement:
--   The Gen Iso Inj construction uses the sgl smul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTateTwistGeneratorMapInjectiveOfSectionsGlu.lean#L85-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTateTwistGeneratorMapInjectiveOfSectionsGlu.lean#L85-L95

import Definitions.hex_1c.hex_b3.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistGeneratorMapIsIsoOfInjSurj
import Definitions.hex_e2.hex_31.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistSectionsLocallyGenerated
import Definitions.hex_e3.hex_72.Def_Development_EtaleCohomology_TateTwists_EtaleLocalPropertyBasicClosure
import Definitions.hex_50.hex_04.Def_Development_EtaleCohomology_TateTwists_EtaleSheafSectionsSeparatedAndGlue
import Definitions.hex_49.hex_2c.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_ZModInj
import Definitions.hex_ba.hex_9f.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistGeneratorMapInjectiveOfSectionsGlu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped TensorProduct DirectSum
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.GenIsoInj

theorem LateralTheory.EtaleFoundations.GenIsoInj.sgl_smul_eq_zero {q : ℕ} {F : Shv (ZMod q)} {U : Scheme.{0}} (c : ℕ) (x : Sec F U)
    (h : c • Sec.map (sglι F) x = 0) : c • x = 0 := by sorry
