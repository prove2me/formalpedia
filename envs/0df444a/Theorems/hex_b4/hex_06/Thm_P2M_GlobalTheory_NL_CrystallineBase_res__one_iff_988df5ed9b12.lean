-- Prove2me | Theorems.hex_b4.hex_06.Thm_P2M_GlobalTheory_NL_CrystallineBase_res__one_iff_988df5ed9b12
-- name    : P2M_GlobalTheory_NL_CrystallineBase_res__one_iff_988df5ed9b12
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:17:40.864576+00:00
-- url     : https://prove2.me/theorems/b4064ed9-640b-5c6f-b23b-2f2499b2a42c
-- title:
--   P2 M Global Theory NL Crystalline Base res  one iff 988df5ed9b12: P2 M Global Theory NL Crystalline Base res  one iff 988df5ed9b12
-- statement:
--   The P2 M Global Theory NL Crystalline Base res  one iff 988df5ed9b12 construction uses the P2 M Global Theory NL Crystalline Base res  one iff 988df5ed9b12 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RestrictJumps.lean#L140-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RestrictJumps.lean#L140-L155

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_f0.hex_da.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ApplyLayers
import Definitions.hex_35.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictCrystallineDeRhamFiniteExt
import Definitions.hex_1b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrystallineCyclotomicLevelOfFinrankInvariants
import Definitions.hex_34.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGammaLayerPadicCoordinates
import Definitions.hex_9f.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueFits
import Definitions.hex_aa.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiQuotientInvariantsLiftRationally
import Definitions.hex_a5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictJumps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.CrystallineBase
variable {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_NL_CrystallineBase_res__one_iff_988df5ed9b12 (P : LocPrime l) (K LL : FinExt l) (n : ℕ)
    (W : LocWach (P.PD K) ↥LL.1 ↥(OL LL) (P.v LL) n) (g : ↥(GK K)) :
    W.resΓ g = 1 ↔ P.χQ (g : GQ l) = 1 := by sorry

alias «GlobalTheory».«NL».«CrystallineBase».«resΓ_one_iff» := P2M_GlobalTheory_NL_CrystallineBase_res__one_iff_988df5ed9b12
