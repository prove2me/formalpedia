-- Prove2me | Theorems.hex_54.hex_ea.Thm_P2M_PositivityTheory_RgUd_Form_LeviSmoothness_stab_exists_unif__846c93bb2321
-- name    : P2M_PositivityTheory_RgUd_Form_LeviSmoothness_stab_exists_unif__846c93bb2321
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T03:54:50.751708+00:00
-- url     : https://prove2.me/theorems/54ea4961-bdbb-520c-9624-05c44d778daf
-- title:
--   P2 M Positivity Theory Rg Ud Form Levi Smoothness stab exists unif  846c93bb2321: P2 M Positivity Theory Rg Ud Form Levi Smoothness stab exists unif  846c93bb2321
-- statement:
--   The P2 M Positivity Theory Rg Ud Form Levi Smoothness stab exists unif  846c93bb2321 construction uses the P2 M Positivity Theory Rg Ud Form Levi Smoothness stab exists unif  846c93bb2321 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/SelfAdjointForms/Stabilizers/ExistsBallPf.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/SelfAdjointForms/Stabilizers/ExistsBallPf.lean#L14-L20

import Definitions.hex_7a.hex_c0.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_Stabilizers_AnnAnti
import Definitions.hex_95.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterAnnihilatorIntegerLattice
import Definitions.hex_d5.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactScaledIntoNhdsStatement
import Definitions.hex_c9.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixIntegralOfAddCharTraceDual
import Definitions.hex_bf.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_Stabilizers_ExistsBallPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix ValuativeRel
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.LeviSmoothness PositivityTheory.RgUd.Form.LeviSmoothness.stab
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_PositivityTheory_RgUd_Form_LeviSmoothness_stab_exists_unif__846c93bb2321 : ∃ ϖ : k, ϖ ≠ 0 ∧ valuation k ϖ < 1 := by sorry

alias «PositivityTheory».«RgUd».«Form».«LeviSmoothness».«stab».«exists_unif'» := P2M_PositivityTheory_RgUd_Form_LeviSmoothness_stab_exists_unif__846c93bb2321
