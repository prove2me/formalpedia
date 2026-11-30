-- Prove2me | Theorems.hex_91.hex_ee.Thm_P2M_PositivityTheory_RgUd_Form_U_Asm_glEmbMat_apply__7b0a65bb7260
-- name    : P2M_PositivityTheory_RgUd_Form_U_Asm_glEmbMat_apply__7b0a65bb7260
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:45:14.208383+00:00
-- url     : https://prove2.me/theorems/91ee912c-dcd8-5461-863e-67825bb18afa
-- title:
--   P2 M Positivity Theory Rg Ud Form U Asm gl Emb Mat apply  7b0a65bb7260: P2 M Positivity Theory Rg Ud Form U Asm gl Emb Mat apply  7b0a65bb7260
-- statement:
--   The P2 M Positivity Theory Rg Ud Form U Asm gl Emb Mat apply  7b0a65bb7260 construction uses the P2 M Positivity Theory Rg Ud Form U Asm gl Emb Mat apply  7b0a65bb7260 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/UnitaryHypotheses/QIterSurjective.lean#L66-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/UnitaryHypotheses/QIterSurjective.lean#L66-L78

import Definitions.hex_38.hex_56.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_UnitaryHypotheses_BlkAtApply
import Definitions.hex_d5.hex_b8.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_HighestDerivProd
import Definitions.hex_8e.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetPhiMinusEquiv
import Definitions.hex_49.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicTwistedKernelDerivativeZeroStatement
import Definitions.hex_c6.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionMirabolicTwistedKernelStatement
import Definitions.hex_62.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_UnitaryHypotheses_QIterSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Asm
open PositivityTheory.RgUd.Form
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_PositivityTheory_RgUd_Form_U_Asm_glEmbMat_apply__7b0a65bb7260 (n : ℕ) (A : Matrix (Fin n) (Fin n) k) (a b : Fin (n + 1)) :
    glEmbMat k n A a b =
      if ha : (a : ℕ) < n then (if hb : (b : ℕ) < n then A ⟨a, ha⟩ ⟨b, hb⟩ else 0)
      else (if a = b then 1 else 0) := by sorry

alias «PositivityTheory».«RgUd».«Form».«U».«Asm».«glEmbMat_apply'» := P2M_PositivityTheory_RgUd_Form_U_Asm_glEmbMat_apply__7b0a65bb7260
