-- Prove2me | Theorems.hex_9f.hex_d3.Thm_P2M_GlobalTheory_CompanionTheory_BZPsiPG_Norm_det_levi__05c15b98d26c
-- name    : P2M_GlobalTheory_CompanionTheory_BZPsiPG_Norm_det_levi__05c15b98d26c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:35:45.613931+00:00
-- url     : https://prove2.me/theorems/9fd3ccd0-3da0-5420-90f1-f2727e4475fe
-- title:
--   P2 M Global Theory Companion Theory BZPsi PG Norm det levi  05c15b98d26c: P2 M Global Theory Companion Theory BZPsi PG Norm det levi  05c15b98d26c
-- statement:
--   The P2 M Global Theory Companion Theory BZPsi PG Norm det levi  05c15b98d26c construction uses the P2 M Global Theory Companion Theory BZPsi PG Norm det levi  05c15b98d26c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeOfProductInducedIso.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeOfProductInducedIso.lean#L45-L48

import Mathlib
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUMOfMem
import Definitions.hex_e1.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantPairingMirabolicVanishing
import Definitions.hex_fc.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductTwoRepsEquivTwoBlockInduction
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_c9.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeOfProductInducedIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.BZPsiPG
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPsiPG GlobalTheory.CompanionTheory.BZPsiPG.Norm
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_CompanionTheory_BZPsiPG_Norm_det_levi__05c15b98d26c (n : ℕ) (g : GL (Fin n) k) :
    GeneralLinearGroup.det ((levi k n g : Mir k n) : GL (Fin (n + 1)) k) = GeneralLinearGroup.det g := by sorry

alias «GlobalTheory».«CompanionTheory».«BZPsiPG».«Norm».«det_levi'» := P2M_GlobalTheory_CompanionTheory_BZPsiPG_Norm_det_levi__05c15b98d26c
