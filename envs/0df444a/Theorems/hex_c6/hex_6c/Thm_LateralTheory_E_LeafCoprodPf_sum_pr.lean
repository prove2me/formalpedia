-- Prove2me | Theorems.hex_c6.hex_6c.Thm_LateralTheory_E_LeafCoprodPf_sum_pr
-- name    : LateralTheory.E.LeafCoprodPf.sum_pr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:04:48.229544+00:00
-- url     : https://prove2.me/theorems/c66cbb55-f6fd-5400-9ad8-d894b3c72dc5
-- title:
--   Leaf Coprod Pf: sum pr
-- statement:
--   The Leaf Coprod Pf construction uses the sum pr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoprodPf.lean#L78-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoprodPf.lean#L78-L96

import Definitions.hex_d2.hex_3e.Def_Development_EtaleCohomology_EtaleSheaves_LeafCompPf
import Definitions.hex_d9.hex_e9.Def_Development_EtaleCohomology_EtaleSheaves_LSchClsPfYon
import Definitions.hex_57.hex_1d.Def_Development_EtaleCohomology_WeilConjectures_GlueOfSig
import Definitions.hex_c0.hex_f2.Def_Development_EtaleCohomology_TateTwists_EtaleChainCochainEvalDifferentialFormulaHolds
import Definitions.hex_01.hex_2c.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoprodPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafCoprodPf
variable (R : Type) [CommRing R]
variable {m : ℕ} (Z : Fin m → Scheme.{0})

theorem LateralTheory.E.LeafCoprodPf.sum_pr : ∑ j, pr R Z j ≫ (free R).map (yoneda.map (Sigma.ι Z j)) = 𝟙 _ := by sorry
