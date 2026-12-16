-- Prove2me | Theorems.hex_4f.hex_42.Thm_GlobalTheory_ShareOn_Alg_top_le_span_single
-- name    : GlobalTheory.ShareOn.Alg.top_le_span_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:33:52.615899+00:00
-- url     : https://prove2.me/theorems/4f424eb4-7a98-50cb-ab15-f4cc51d23695
-- title:
--   Alg: top le span single
-- statement:
--   The Alg construction uses the top le span single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankEqOfSemilinear.lean#L72-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankEqOfSemilinear.lean#L72-L83

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_GreenSeriesSt
import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLevelFlagDomainCuspFormRanksShiftedWeightsStatement
import Definitions.hex_bb.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLevelFlagDomainEigenspaceShareStatement
import Definitions.hex_99.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteCuspFormsFiniteRegularRepresentationStatement
import Definitions.hex_71.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWhittakerCharacterPairStatement
import Definitions.hex_66.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShareSizeBoundsAlongFamilyStatement
import Definitions.hex_e8.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankIInfKerEqOfIsBaseChangeFamilyStatement
import Definitions.hex_53.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEqOfSemilinear
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Module
open GlobalTheory GlobalTheory.ShareOn GlobalTheory.ShareOn.Alg

theorem GlobalTheory.ShareOn.Alg.top_le_span_single {LL W : Type} [Field LL] [AddCommGroup W] [Module ℂ W] {n : ℕ}
    (σ : LL →+* ℂ) (f : (Fin n → LL) →ₛₗ[σ] W) (hsp : Submodule.span ℂ (Set.range f) = ⊤) :
    ⊤ ≤ Submodule.span ℂ (Set.range fun k => f (Pi.single k 1)) := by sorry
