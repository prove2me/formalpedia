-- Prove2me | Theorems.hex_95.hex_fd.Thm_P2M_GlobalTheory_DualLoc_use__0500b0bf5511
-- name    : P2M_GlobalTheory_DualLoc_use__0500b0bf5511
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:53:42.73539+00:00
-- url     : https://prove2.me/theorems/95fd50df-1389-5e90-868b-69b636b7dd76
-- title:
--   P2 M Global Theory Dual Loc use  0500b0bf5511: P2 M Global Theory Dual Loc use  0500b0bf5511
-- statement:
--   The P2 M Global Theory Dual Loc use  0500b0bf5511 construction uses the P2 M Global Theory Dual Loc use  0500b0bf5511 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalizationHermitianDualEq.lean#L56-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalizationHermitianDualEq.lean#L56-L61

import Mathlib
import Definitions.hex_95.hex_1c.Def_Formalism_LocalToGlobal_Columns_HeckeInertComm
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_85.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PatchAtSelf
import Definitions.hex_1b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalizationHermitianDualEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Formalism.L2.Col GlobalTheory.InertExchange
open Classical
open GlobalTheory GlobalTheory.DualLoc
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}

theorem P2M_GlobalTheory_DualLoc_use__0500b0bf5511 (Q : HeightOneSpectrum (𝓞 E)) (A B : Submodule (𝓞 E) (Sp E n))
    (hA : Submodule.IsLattice E A) (hB : Submodule.IsLattice E B)
    (h : localization₂ (conjPrime₂ Q).asIdeal A = localization₂ (conjPrime₂ Q).asIdeal B) :
    localization₂ Q.asIdeal (dual (hStd E n) A) = localization₂ Q.asIdeal (dual (hStd E n) B) := by sorry

alias «GlobalTheory».«DualLoc».«use₅» := P2M_GlobalTheory_DualLoc_use__0500b0bf5511
